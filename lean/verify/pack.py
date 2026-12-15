"""Package the checked proof and replay it again from the extracted archive."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import zipfile

from build import BIN, PACKAGES, PROJECT, digest, sources
from replay import EXPORT, TARGETS


CHECKER_FILES = (
    "leanchecker.exe", "libInit_shared.dll", "libleanshared.dll", "libleanshared_1.dll",
    "libleanshared_2.dll", "libLake_shared.dll", "libc++.dll", "zlib1.dll",
)


def verify_replay(directory, log, binaries=None):
    args = [sys.executable, "-B", "verify/replay.py"]
    if binaries is not None:
        args.extend(["--bin", binaries.resolve()])
    with log.open("wb") as stream:
        subprocess.run(args, cwd=directory, stdout=stream, stderr=subprocess.STDOUT, check=True)
    require_success(log)


def require_success(log):
    text = log.read_text("utf8")
    if "Lean default kernel accepts the solution" not in text or "leanchecker exit 0" not in text:
        raise ValueError(f"Kernel confirmation missing in {log}")


def pack(build, binaries, packages, destination):
    plan = sources()
    inventory = json.loads((build / "sources.json").read_text("utf8"))
    if inventory != {name: digest(path) for name, path in plan.items()}:
        raise ValueError("Source inventory does not match audited build")
    audit = (build / "Audit.log").read_text("utf8")
    if f"{len(plan)-1} modules," not in audit or audit.count("Native type ST.") != len(TARGETS):
        raise ValueError("Incomplete audit")
    require_success(build / "replay.log")
    sha = digest(build / EXPORT)
    if sha not in (build / "replay.log").read_text("utf8"):
        raise ValueError("Build replay refers to a different export")
    files = {path.relative_to(PROJECT).as_posix(): path for path in plan.values()}
    for name in ("README.md", "verify/build.py", "verify/replay.py", "verify/pack.py"):
        files[name] = PROJECT / name
    for name in ("Audit.log", "build.log", "replay.log", "dependencies.json", "sources.json",
                 EXPORT, Path(EXPORT).with_suffix(".sha256").name):
        files[name] = build / name
    files["lean-toolchain"] = packages.parent.parent / "lean-toolchain"
    files["licenses/Mathlib-LICENSE"] = packages / "mathlib/LICENSE"
    for name in ("LICENSE", "LICENSES"):
        files[f"runtime/windows-x64/{name}"] = binaries.parent / name
    for name in CHECKER_FILES:
        files[f"runtime/windows-x64/bin/{name}"] = binaries / name
    destination.mkdir(parents=True, exist_ok=True)
    final = destination / "ShrinkingTargets-4.36.0-offline.zip"
    if final.exists():
        raise FileExistsError(final)
    extracted = Path(tempfile.mkdtemp(dir=build, prefix="unpacked-"))
    archive = extracted.with_suffix(".zip")
    print("Packing", len(files), "files", flush=True)
    with zipfile.ZipFile(archive, "x", zipfile.ZIP_DEFLATED, compresslevel=5) as output:
        for name, path in files.items():
            output.write(path, name)
    with zipfile.ZipFile(archive) as zipped:
        if zipped.namelist() != list(files):
            raise ValueError("ZIP inventory mismatch")
        zipped.extractall(extracted)
    for name, path in files.items():
        if digest(extracted / name) != digest(path):
            raise ValueError(f"Extracted file differs: {name}")
    print("Verified all extracted files in", extracted.name, flush=True)
    print("Replaying with the bundled Windows checker", flush=True)
    verify_replay(extracted, build / "offline-check.log")
    print((build / "offline-check.log").read_text("utf8"), flush=True)
    archive.rename(final)
    checksum = digest(final)
    final.with_suffix(".sha256").write_text(f"{checksum}  {final.name}\n", "ascii")
    print(final.name, final.stat().st_size, "bytes", checksum, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("--bin", type=Path, default=BIN)
    parser.add_argument("--packages", type=Path, default=PACKAGES)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    pack(args.build.resolve(), args.bin.resolve(), args.packages.resolve(),
         (args.out or args.build.parent).resolve())
