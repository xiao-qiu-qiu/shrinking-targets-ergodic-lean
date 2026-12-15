# Independent Verification Guide — Ergodic Averages Along Shrinking-Target Hits (`ST`)

## Fast-Track Offline Kernel Replay (Zero Mathlib / Lake Needed)

1. Install official **Lean 4.36.0** (`commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and **Python 3.10+**.
2. Download and unzip the binary-free cross-platform kernel bundle `ShrinkingTargets-4.36.0-kernel.zip` (69.92 MB, SHA-256 `955f548b915e5955b5f92e3a9ba28a3459f51dc8e9f5233be749123ee1fefc14`).
3. Run from the extracted root directory:

```bash
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

*(On Linux/macOS/Windows, if `leanchecker` from Lean 4.36.0 is already on your `PATH`, you may omit `--bin`. You can also run `python -I -B verify/replay.py --inspect-only` first to check hashes, Lean commit, targets, proof chain, and axioms without invoking `leanchecker`.)*

### Expected Output (Exit Code `0`)
- `SHA-256 93262de28b28a76f6ee09f46b7142be9b465eadb6d4e775a6f8aed6b3482c897` (`shrinking-targets.jsonl`, 448,715,795 bytes, 46,558 theorem entries)
- All 3 native top-level targets verified:
  - `ST.universal_ergodic`
  - `ST.bernoulli_counterexample`
  - `ST.fourier_counting`
- All 23 proof-chain dependencies verified
- `Axioms Classical.choice, Quot.sound, propext`
- `Empty directory, LEAN_PATH unset, leanchecker --from-export`
- `Lean default kernel accepts the solution`
- `leanchecker exit 0`

## Optional: Full Source Rebuild From Scratch

All 80 Lean proof modules (`lean/src/*.lean`) and the deterministic build script (`lean/verify/build.py`) are included in this repository. With official Lean 4.36.0 and Mathlib locked at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` built in `<deps>/.lake/packages`:

```bash
python -B lean/verify/build.py --out ./rebuild-out --bin /path/to/lean-4.36.0/bin --packages /path/to/deps/.lake/packages
```
