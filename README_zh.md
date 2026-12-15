# 沿收缩靶命中时刻的遍历平均：次缺项性与 $L^1$ 边界（Lean 4）

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#核验摘要与-ai-贡献声明)
[![Pure Mathlib](https://img.shields.io/badge/Dependencies-Pure%20Mathlib-informational.svg)](#核验摘要与-ai-贡献声明)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [English README](README.md) · [英文论文 PDF (11 页)](paper/shrinking_targets_paper.pdf) · [中文版 PDF (3 页)](paper/shrinking_targets_paper_zh.pdf) · [独立核验指南](verify/AGENT_VERIFY_GUIDE.md)

本项目使用 **Lean 4.36.0 + 纯 Mathlib** 无条件形式化并完整回答了 Saavedra-Araya（*Int. Math. Res. Not.* 2026, rnag194, `10.1093/imrn/rnag194`）关于实数收缩靶命中时刻 $\Lambda_y = \{n \ge 1 : \{u_n y\} \in I_n\}$ 遍历平均的 **Question 3（全部两部分）**。

---

## 核心定理（`ST` 命名空间，3 条原生顶层声明）

[`lean/src/ShrinkingTargets.lean`](lean/src/ShrinkingTargets.lean) 中的全部 3 条顶层定理声明类型均**零项目自定义常量**（纯 Lean 4 + Mathlib 原生表达）：

1. **`ST.universal_ergodic`**（Theorem 1，肯定回答 Question 3(i) 全参数区 $0<a<1, 0\le\delta<1$，并解决严格缺项 $L^1$ 情形）：对几乎处处的 $y \in [0,1]$，命中集无限且其递增枚举 $(b_k)$ 对所有保概率系统、所有 $1 < p \le \infty$ 及实/复值 $f \in L^p(\mu)$ 均逐点且 $L^p$ 收敛到条件期望 $\mathbb{E}_\mu(f \mid \mathcal{I}_T)$；当 $\delta=0, 0<a<1/2$ 时对 $p=1$ 亦成立。
2. **`ST.bernoulli_counterexample`**（Theorem 2，否定回答一般次缺项情形的 Question 3(ii)）：对任意 $0<a<1$ 和非负零列 $\eta_n \to 0$，存在严格递增正整数列 $(u_n)$ 满足 $u_{n+1}/u_n \ge 1 + \eta_n$ 且对所有 $\delta > 0$ 满足次缺项界，配合先于 $y$ 选定的固定双侧 Bernoulli 移位与非负 $f \in L^1$，使得几乎处处的 $y$ 与几乎处处的 $z$ 上遍历平均的上极限为 $+\infty$。
3. **`ST.fourier_counting`**（Theorem 3，奇异测度计数与质量维数）：对满足对数 Fourier 衰减 $|\widehat{\nu}(t)| \ll (\log(2+|t|))^{-(1+a)/(1-\delta)}$ 的任意实线概率测度 $\nu$ 与固定子集 $A \subseteq \mathbb{N}$，给出误差 $O_{y,\varepsilon}(M^\varepsilon\sqrt{1+S_A(M)})$、上质量维数 $\max(\overline{d}(A)-a, 0)$、维数传递性与 $\overline{d}(A)<a$ 时的几乎必然有限性。

---

## 零依赖离线内核复验（无需安装 Mathlib / Lake）

从 **GitHub Release (`v1.0.0`)** 下载不含任何可执行文件的跨平台内核包 `ShrinkingTargets-4.36.0-kernel.zip`（69.92 MB），解压后使用官方 **Lean 4.36.0** 与 Python 3.10+ 运行：

```bash
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

预期核验输出（退出码 `0`）：
- `SHA-256 93262de28b28a76f6ee09f46b7142be9b465eadb6d4e775a6f8aed6b3482c897`（`shrinking-targets.jsonl`，448,715,795 字节，46,558 条导出定理记录）
- 全部 3 条主定理与 23 条证明链依赖核验通过，公理严格限定为 `{Classical.choice, Quot.sound, propext}`
- `Lean default kernel accepts the solution` · `leanchecker exit 0`

---

## 核验摘要与 AI 贡献声明

- **证明语料规模**：80 个纯 Mathlib 模块、1,263 条声明（含 983 条定理），零 `sorry`、零自定义公理、顶层陈述零自定义常量。
- **AI 贡献声明**：本研究通过人机协作完成。核心数学证明与纯 Mathlib 的 Lean 4 形式化工作**主要由 AI 系统完成**（GPT-6.3-Astra，经由 Dots 与 Codex）；**Gemini 4 Neon**（经由 Antigravity）协助完成独立审计、无二进制跨平台验算包封装、论文排版、中文版编写与仓库整理。人类作者负责选题定向、工作流编排、独立复核及学术规范把关，并对公开发布的全部内容负责。
