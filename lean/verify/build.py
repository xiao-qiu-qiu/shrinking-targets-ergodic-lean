"""Build the entire local import graph in an empty project object directory."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

from replay import EXPORT, TARGETS, inspect


PROJECT = Path(__file__).resolve().parent.parent
ENV = PROJECT.parent.parent / "env"
BIN = ENV / "tools/lean-4.36.0-windows/bin"
PACKAGES = ENV / "h2-4.36/lean/.lake/packages"
LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
FLAGS = ["-j1", "-M8192", "--tstack=65536", "-DautoImplicit=false",
         "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]


def digest(path):
    with path.open("rb") as stream:
        h = hashlib.sha256()
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
        return h.hexdigest()


def sources():
    modules = {p.stem: p for p in sorted((PROJECT / "src").glob("*.lean"))}
    plan = {}
    pending = set()

    def visit(name):
        if name in plan:
            return
        if name in pending or name not in modules:
            raise ValueError(f"Cycle or unknown import {name}")
        pending.add(name)
        text = modules[name].read_text("utf8")
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|run_cmd|sorryAx)\b", text):
            raise ValueError(f"Review proof source {name}")
        for dep in re.findall(r"^import\s+([\w.]+)", text, re.M):
            if not dep.startswith("Mathlib."):
                visit(dep)
        pending.remove(name)
        plan[name] = modules[name]

    visit("ShrinkingTargets")
    if modules.keys() != plan.keys():
        raise ValueError(f"Unreachable source modules {modules.keys() - plan.keys()}")
    plan["Audit"] = PROJECT / "verify/Audit.lean"
    return plan


def build():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--bin", type=Path, default=BIN)
    parser.add_argument("--packages", type=Path, default=PACKAGES)
    args = parser.parse_args()
    binaries, packages = args.bin.resolve(), args.packages.resolve()
    spec = json.loads((packages.parent.parent / "lake-manifest.json").read_text("utf8"))
    pins = {entry["name"]: entry["rev"] for entry in spec["packages"]}
    if pins.get("mathlib") != MATHLIB:
        raise ValueError("Wrong Mathlib pin")
    version = subprocess.check_output([binaries / "lean", "--version"], text=True).strip()
    if "version 4.36.0," not in version or LEAN not in version:
        raise ValueError(version)
    plan = sources()
    inventory = {name: digest(path) for name, path in plan.items()}
    args.out.mkdir(parents=True, exist_ok=True)
    fresh = Path(tempfile.mkdtemp(dir=args.out.resolve(), prefix="clean-"))
    print(fresh, flush=True)
    objects = fresh / "objects"
    objects.mkdir()
    env = os.environ.copy()
    for var in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(var, None)
    env["LEAN_NUM_THREADS"] = "1"
    roots = [objects] + [packages / name / ".lake/build/lib/lean" for name in pins]
    env["LEAN_PATH"] = os.pathsep.join(map(str, roots))
    (fresh / "sources.json").write_text(json.dumps(inventory, indent=2) + "\n", "utf8")
    (fresh / "dependencies.json").write_text(json.dumps(pins, indent=2) + "\n", "utf8")
    with (fresh / "build.log").open("w", encoding="utf8") as log:
        print(version, f"Mathlib {MATHLIB}", " ".join(FLAGS), sep="\n", file=log, flush=True)
        for i, (name, path) in enumerate(plan.items(), 1):
            print(f"{i}/{len(plan)} {name}", flush=True)
            start = time.monotonic()
            result = subprocess.run(
                [binaries / "lean", *FLAGS, "-o", objects / f"{name}.olean", path.name],
                env=env, cwd=path.parent, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            (fresh / f"{name}.log").write_bytes(result.stdout)
            if result.returncode or (name != "Audit" and result.stdout):
                sys.stdout.buffer.write(result.stdout)
                sys.stdout.flush()
            result.check_returncode()
            print(f"PASS {name} {time.monotonic() - start:.1f}s", file=log, flush=True)
    if {name: digest(path) for name, path in sources().items()} != inventory:
        raise ValueError("Source inventory changed during compilation")
    audit = (fresh / "Audit.log").read_text("utf8")
    audited = set(re.findall(r"^Audited (\w+) ", audit, re.M))
    native = set(re.findall(r"^Native type ([\w.]+) ", audit, re.M))
    if audited != set(plan) - {"Audit"} or native != set(TARGETS):
        raise ValueError("Incomplete audit")
    print("Full audit passed. Exporting joint proof.", flush=True)
    export = fresh / EXPORT
    with export.open("xb") as stream:
        subprocess.run([binaries / "leanexport", "ShrinkingTargets", "--", *TARGETS],
                       env=env, cwd=fresh, stdout=stream, check=True)
    export.with_suffix(".sha256").write_text(f"{digest(export)}  {EXPORT}\n", "ascii")
    inspect(export)


if __name__ == "__main__":
    build()
