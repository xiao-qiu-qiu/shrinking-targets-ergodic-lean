"""Inspect and replay a joint Lean export with no project or library search path."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


TARGETS = ("ST.universal_ergodic", "ST.bernoulli_counterexample", "ST.fourier_counting")
CHAIN = {
    "ST.near_walk_bound", "ST.spectral_bound", "ST.smooth_variance", "ST.hit_variance",
    "ST.count_of_variance", "ST.target_variance", "ST.limsup_logCount_eq",
    "ST.band_measure", "ST.batch_mean", "ST.cost_ae", "ST.grid_to_multiplier",
    "ST.multiplier_ae", "ST.lacunary_lag", "ST.shell_weak", "ST.birkhoff_ae",
    "ST.good_ae", "ST.endpoint_ae", "ST.norm_of_ae", "ST.selected_ae_nth",
    "ST.large_bins", "ST.active_generations", "ST.integer_count", "ST.Bern.ae_spikes",
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPORT = "shrinking-targets.jsonl"


def inspect(path):
    expected = path.with_suffix(".sha256").read_text("ascii").split()[0]
    sha = hashlib.sha256()
    names = [""]
    axioms, proofs = set(), set()
    required = set(TARGETS) | CHAIN
    count = 0
    with path.open("rb") as stream:
        header = stream.readline()
        sha.update(header)
        meta = json.loads(header)["meta"]
        if (meta["lean"]["version"] != "4.36.0" or meta["format"]["version"] != "3.1.0"
                or meta["lean"]["githash"] != "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"):
            raise ValueError("Unexpected Lean or export version")
        for line in stream:
            sha.update(line)
            if not line.startswith((b'{"in":', b'{"thm":', b'{"axiom":')):
                continue
            item = json.loads(line)
            if "in" in item:
                if item["in"] != len(names):
                    raise ValueError("Nonconsecutive name table")
                part = item.get("str", item.get("num"))
                prefix = names[part["pre"]]
                token = str(part.get("str", part.get("i")))
                names.append(f"{prefix}.{token}" if prefix else token)
            elif "axiom" in item:
                entry = item["axiom"]
                name = names[entry["name"]]
                if name not in AXIOMS or entry["isUnsafe"] or name in axioms:
                    raise ValueError(f"Unexpected axiom {name}")
                axioms.add(name)
            else:
                count += 1
                entry = item["thm"]
                name = names[entry["name"]]
                if name in required:
                    if "value" not in entry or name in proofs:
                        raise ValueError(f"Invalid theorem {name}")
                    proofs.add(name)
    if sha.hexdigest() != expected.lower():
        raise ValueError("SHA-256 mismatch")
    if axioms != AXIOMS or proofs != required:
        raise ValueError(f"Axioms {axioms}, missing proofs {required - proofs}")
    print("SHA-256", sha.hexdigest())
    print(path.stat().st_size, "bytes,", count, "theorem entries")
    print("Targets", ", ".join(TARGETS))
    print("Proof dependencies", ", ".join(sorted(CHAIN)))
    print("Axioms", ", ".join(sorted(axioms)), flush=True)


def replay(path, binaries=None):
    inspect(path)
    bundled = Path(__file__).resolve().parent.parent / "runtime/windows-x64/bin"
    if binaries is None and os.name == "nt" and bundled.is_dir():
        binaries = bundled
    checker = shutil.which("leanchecker", path=str(binaries.resolve()) if binaries else None)
    if not checker:
        raise FileNotFoundError("Pass --bin with the Lean 4.36.0 binary directory")
    env = os.environ.copy()
    for var in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(var, None)
    env["LEAN_NUM_THREADS"] = "1"
    if os.name == "nt" and binaries is not None:
        env["PATH"] = str(Path(os.environ["SystemRoot"]) / "System32")
    with tempfile.TemporaryDirectory(prefix="shrinking-targets-", dir=path.resolve().parent) as empty:
        print("Empty directory, LEAN_PATH unset, leanchecker --from-export", flush=True)
        subprocess.run([Path(checker).resolve(), "--from-export", path.resolve()],
                       cwd=empty, env=env, check=True)
    print("leanchecker exit 0", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", nargs="?", type=Path,
                        default=Path(__file__).resolve().parent.parent / EXPORT)
    parser.add_argument("--bin", type=Path)
    parser.add_argument("--inspect-only", action="store_true")
    args = parser.parse_args()
    if args.inspect_only:
        inspect(args.export)
    else:
        replay(args.export, args.bin)


if __name__ == "__main__":
    main()
