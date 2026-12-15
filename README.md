# Ergodic Averages Along Shrinking-Target Hits: Sublacunarity and the $L^1$ Boundary (Lean 4)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#verification-summary)
[![Pure Mathlib](https://img.shields.io/badge/Dependencies-Pure%20Mathlib-informational.svg)](#verification-summary)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [中文说明 (README_zh.md)](README_zh.md) · [English Paper PDF (11 pages)](paper/shrinking_targets_paper.pdf) · [中文版 PDF (3 pages)](paper/shrinking_targets_paper_zh.pdf) · [Verification Guide](verify/AGENT_VERIFY_GUIDE.md)

An unconditional, **pure-Mathlib Lean 4.36.0** formalization and self-contained 11-page manuscript **answering both parts of Saavedra-Araya's Question 3** (*Int. Math. Res. Not.* 2026, rnag194, `10.1093/imrn/rnag194`) on ergodic averages along real shrinking-target hitting times $\Lambda_y = \{n \ge 1 : \{u_n y\} \in I_n\}$ with target measure $n^{-a}$ ($0<a<1$) and $\delta$-sublacunary dilations $u_{n+1}/u_n \ge 1 + c n^{-\delta}$ ($0\le\delta<1$).

---

## Main Results (3 Native Theorems in `ST`)

All three top-level declarations in [`lean/src/ShrinkingTargets.lean`](lean/src/ShrinkingTargets.lean) use **zero custom project constants** in their types (strictly standard Lean 4 and Mathlib primitives):

- **`ST.universal_ergodic`** (Theorem 1 — answers Question 3(i) affirmatively across the full range $0<a<1, 0\le\delta<1$, and settles the lacunary $L^1$ case): for a.e. $y \in [0,1]$, $\Lambda_y$ is infinite and its increasing enumeration $(b_k)$ is universally pointwise good and $L^p$-ergodic (converging to $\mathbb{E}_\mu(f\mid\mathcal{I}_T)$) for **every** probability-preserving system $(Z,\mu,T)$, every $1 < p \le \infty$, and every real or complex $f \in L^p(\mu)$; when $\delta = 0$ and $0 < a < 1/2$, both conclusions also hold for $p = 1$.
- **`ST.bernoulli_counterexample`** (Theorem 2 — answers Question 3(ii) negatively in general): for every $0 < a < 1$ and every nonnegative $\eta_n \to 0$, there exist strictly increasing positive integers $(u_n)$ with $u_{n+1}/u_n \ge 1 + \eta_n$ satisfying the $\delta$-sublacunary gap bound for **every** $\delta > 0$, together with a fixed two-sided Bernoulli shift and nonnegative $f \in L^1$ (chosen before $y$), such that for a.e. $y$ and a.e. $z$, $\limsup_{K\to\infty} K^{-1} \sum_{k<K} f(T^{b_k} z) = +\infty$.
- **`ST.fourier_counting`** (Theorem 3 — singular-measure counting & mass dimension): for any probability measure $\nu$ on $\mathbb{R}$ with Fourier decay $|\widehat{\nu}(t)| \ll (\log(2+|t|))^{-(1+a)/(1-\delta)}$ and any fixed $A \subseteq \mathbb{N}$, for $\nu$-a.e. $y$ and every $\varepsilon > 0$, $|\Lambda_y \cap A \cap [1,M]| = S_A(M) + O_{y,\varepsilon}(M^\varepsilon \sqrt{1+S_A(M)})$, yielding upper mass dimension $\max(\overline{d}(A)-a, 0)$, preservation of mass dimension, and almost sure finiteness when $\overline{d}(A) < a$.

---

## Offline Kernel Replay (Zero Mathlib / Lake Needed)

Download the binary-free cross-platform kernel bundle `ShrinkingTargets-4.36.0-kernel.zip` (69.92 MB) from **GitHub Release (`v1.0.0`)**, unzip it, and run with official **Lean 4.36.0** (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Python 3.10+:

```bash
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

Expected verified output (exit code `0`):
- `SHA-256 93262de28b28a76f6ee09f46b7142be9b465eadb6d4e775a6f8aed6b3482c897` (`shrinking-targets.jsonl`, 448,715,795 bytes, 46,558 theorem entries)
- All 3 targets (`ST.universal_ergodic`, `ST.bernoulli_counterexample`, `ST.fourier_counting`) + 23 proof-chain dependencies verified
- Axioms strictly `{Classical.choice, Quot.sound, propext}`
- `Lean default kernel accepts the solution` · `leanchecker exit 0`

---

## Verification Summary & AI Contribution Statement

- **Proof corpus**: 80 pure-Mathlib Lean 4.36.0 modules, 1,263 declarations (983 theorems), zero `sorry`, zero custom axioms, zero custom constants in top-level signatures.
- **AI Contribution Statement**: This work was conducted through human–AI collaboration. The mathematical proofs and Lean 4 formalization were developed **primarily by AI systems** (GPT-6.3-Astra via Dots and Codex) purely over Mathlib. **Gemini 4 Neon** (via Antigravity) assisted with independent auditing, binary-free cross-platform verification-kit packaging, manuscript editing, the Chinese edition, and repository setup. The human author directed problem selection, workflow orchestration, independent verification, and academic integrity review, and assumes responsibility for the published results.
