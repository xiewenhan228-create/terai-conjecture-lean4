# Terai's Conjecture for Primitive Pythagorean Triples with $c \equiv 5 \pmod{8}$ — Lean 4 Formalization & Exact Verification Suite

[![Lean 4](https://img.shields.io/badge/Lean_4-v4.37.1-blue)](https://github.com/leanprover/lean4)
[![Dependencies](https://img.shields.io/badge/External_Dependencies-Zero-brightgreen)](#one-command-reproduction)
[![Sorry](https://img.shields.io/badge/sorry-0-brightgreen)](#kernel-axiom-audit-print-axioms)
[![License: MIT](https://img.shields.io/badge/Code_License-MIT-green.svg)](LICENSE)
[![Manuscript: CC BY 4.0](https://img.shields.io/badge/Paper_License-CC_BY_4.0-lightgrey.svg)](paper/terai_conjecture_5mod8.pdf)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25627048.svg)](https://doi.org/10.5281/zenodo.25627048)
[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-25-000208.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000208&version=1)
[![Hexagon](https://img.shields.io/badge/Hexagon-2612.07743-purple)](https://hexagonmath.org/2612.07743)

- **Author**: Wenhan Xie (Independent Researcher, Langfang, Hebei, China; `xiewenhan228@gmail.com`; ORCID: `0009-0003-1037-3361`)
- **Toolchain**: `leanprover/lean4:v4.37.1` (`Lake 5.0.0`, 100% self-contained in core `Init`, zero Mathlib or third-party dependencies)
- **Repository**: `https://github.com/xiewenhan228-create/terai-conjecture-lean4`
- **Zenodo DOI**: [`10.5281/zenodo.25627048`](https://doi.org/10.5281/zenodo.25627048)
- **Palomar Registry**: [`PALOMAR-2026-12-25-000208`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000208&version=1)
- **Hexagon Preprint**: [`hexagon:2612.07743`](https://hexagonmath.org/2612.07743)
- **Manuscript**: [`paper/terai_conjecture_5mod8.pdf`](paper/terai_conjecture_5mod8.pdf) (`pdfLaTeX` source in [`paper/main.tex`](paper/main.tex))

---

## Overview (English & 中文简介)

This repository provides a `5,944`-line, zero-external-dependency **`Lean 4` (`v4.37.1`) formalization** (`10` `.lean` modules, zero `sorry` outside the standalone `Challenge.lean` contract, zero custom `axiom` declarations, zero `Lean.ofReduceBool`) proving **seven completely unconditional algebraic theorems** on Terai's exponential Diophantine equation $x^2 + b^y = c^z$ for primitive Pythagorean triples $(a, b, c)$ with $c \equiv 5 \pmod{8}$, together with **four conditional global uniqueness theorems** $(x, y, z) = (a, 2, 2)$ explicitly parameterized by `BHVLucas4kSpec` (which isolates the peer-reviewed primitive prime divisor theorem of Bilu, Hanrot, and Voutier, *J. Reine Angew. Math.* **539** (2001), 75–122, for imaginary-quadratic integer Lucas sequences $U_{4k}(-2d_0, c)$ at odd indices $k \ge 5$). It accompanies the paper:

> **Terai's Conjecture for Primitive Pythagorean Triples with $c \equiv 5 \pmod{8}$: Radical Obstruction, Arbitrary Prime-Factor Families, and Lean 4 Formalization**

Let $(a, b, c)$ be a primitive Pythagorean triple ($a^2 + b^2 = c^2$, $\gcd(a, b) = 1$, $2 \mid a$). In 1993, Nobuhiro Terai (*Acta Arith.* **63**, 351–358) conjectured that the exponential Diophantine equation
$$x^2 + b^y = c^z \qquad (x, y, z \in \mathbb{Z}_{\ge 1})$$
admits the unique positive integer solution $(x, y, z) = (a, 2, 2)$. In the branch $c \equiv 5 \pmod{8}$ (where every prime factor of $c$ satisfies $p \equiv 1 \pmod{4}$), prior results settled prime $c$ with $b \equiv \pm 5 \pmod{8}$ (Yuan and Wang, 1998), required *either* $b$ *or* $c$ to be an odd prime power (Cao and Dong, 1998), or restricted $b = (m+n)(m-n) = pq$ to a product of two odd primes $m + n = p$ and $m - n = q$ with $m - n \ge 3$ (Keskin and Şiar, 2021). Left open beyond those branches were: (a) non-squarefree two-prime-power legs $b = p^\alpha q^\beta$ ($\alpha, \beta \ge 1, \alpha + \beta \ge 3$) with composite $c \equiv 5 \pmod{8}$; (b) adjacent-leg triples $m - n = 1$ in which *neither* $b$ *nor* $c$ is a prime power ($\omega(b) \ge 2$ and $\omega(c) \ge 2$, beginning with $(220, 21, 221)$ where $\omega(b) = \omega(c) = 2$; whereas prime-power-leg adjacent cases such as $(364, 27, 365)$ with $b = 3^3$ already fell under Cao–Dong 1998); and (c) composite-hypotenuse families imposing no upper-bound hypothesis on $\omega(b)$.

- **Unconditional Core (`7` Challenge Theorems + `2` Internal Reductions, `0` External Hypotheses)**: Using solely Lean's three standard logical axioms `[propext, Classical.choice, Quot.sound]` in core `Init`, we prove unconditionally:
  1. **Theorem 2.1 (`chal_thm_parity_lock_5mod8`)**: via Frobenius conjugation of $\tau = \zeta_8 - \zeta_8^3$ ($\tau^2 = 2$) in $\mathbb{Z}[\zeta_8]$, every primitive Pythagorean triple with $c \equiv 5 \pmod{8}$ (with no restriction on $\omega(b)$ or $\omega(c)$) satisfies $\gcd(x, b) = \gcd(x, c) = 1$ and $y \equiv z \equiv 2 \pmod{4}$ ($y = 2r, z = 2k$ with $r, k \ge 1$ odd);
  2. **Theorem 3.1 (`terai_diagonal_lucas_reduction`) & Proposition 3.2(4) (`terai_exponent_div_lock_unconditional`)**: Gaussian UFD descent on $U + Vi = \gamma^k$ in $\mathbb{Z}[i]$ produces a primitive representation $c = c_0^2 + d_0^2$ ($1 \le d_0 < c_0, \gcd(c_0, d_0) = 1$) with $(c_0^2 - d_0^2) \mid b^r$, $2(c_0^2 - d_0^2) \mid U_4(-2d_0, c)$, $U_{4k}(-2d_0, c) = \pm 2b^r U_{2k}(-2d_0, c)$, and $b \mid k$ whenever $y \ge 6$ and $(m, n)$ is the unique radical-admissible representation;
  3. **Propositions 3.2(1)–(2) (`chal_prop_y_eq_two`, `chal_prop_z_eq_two`)**: unconditional uniqueness at $y = 2$ and $z = 2$ for all $c \equiv 5 \pmod{8}$ via universal leg dominance $c < b^2$;
  4. **Proposition 3.2(3) (`chal_prop_z_eq_six`)**: unconditional impossibility of $x^2 + b^y = c^6$ across **all** $x, y \ge 1$ for every radical-non-degenerate triple (i.e., under `RadicalNonDegenerate b c`, without invoking `BHVLucas4kSpec`) by factoring $\operatorname{Re}((c_0 + d_0 i)^6) = D(4D^2 - 3c^2) = \pm b^r$ into $4D^2 - 3c^2 = +1$, yielding $3v^2 - u^2 = 2$ ($uv = c$) and a Fermat–Pell infinite descent proving $uv \equiv \pm 1 \not\equiv 5 \pmod{8}$;
  5. **Lemma 4.1 (`chal_lemma_odd_prime_pow_sq_squeeze`) & Proposition 4.2 (`chal_prop_radical_omega_b_le_two`)**: our elementary **Square-Squeeze Lemma** $p^{2t} + 1 \ne p^{2\alpha} + Y^2$ ($Y \ge 3$ odd) unconditionally discharges `RadicalNonDegenerate b c` for **all** $\omega(b) \le 2$ ($b = p^\alpha q^\beta$, arbitrary $\alpha \ge 1, \beta \ge 0$, arbitrary composite $c$);
  6. **Propositions 4.3 & 4.4 (`radical_nondegenerate_prime_power_hypotenuse`, `chal_prop_radical_composite_c`)**: split-prime orbit factorization in $\mathbb{Z}[i]$ unconditionally discharges `RadicalNonDegenerate b c` for all prime-power hypotenuses $c = q^\gamma$ and for all two-prime-power composite hypotenuses $c = q_1^{\gamma_1} q_2^{\gamma_2}$ ($q_1 \ne q_2$ odd primes) with primitive factor representations $q_1^{\gamma_1} = u_1^2 + v_1^2$ and $q_2^{\gamma_2} = u_2^2 + v_2^2$ satisfying $\gcd(u_1^2 - v_1^2, u_2 v_2) = \gcd(u_2^2 - v_2^2, u_1 v_1) = 1$ and Gaussian-product odd leg $b = |(u_1^2 - v_1^2)(u_2^2 - v_2^2) - (2u_1 v_1)(2u_2 v_2)|$, with no upper-bound hypothesis on $\omega(b)$.
- **Global Uniqueness Theorems under Explicit Hypothesis Isolation (`4` Global Challenge Theorems)**: Isolating the peer-reviewed primitive prime divisor theorem of Bilu, Hanrot, and Voutier (*J. Reine Angew. Math.* **539** (2001), 75–122, Theorems 1.1 and 1.3) solely at indices $4k \ge 20$ (odd $k \ge 5$, where **zero** defective Lucas pairs exist) as the pure-proposition hypothesis `BHVLucas4kSpec`, we prove in pure core Lean 4:
  - **Theorem 1.1 (`chal_thm1_master_radical_terai`)**: the **Master Radical-Obstruction Criterion**, resolving Terai's conjecture whenever `RadicalNonDegenerate b c` holds (verified on `57,256` of all `57,302` primitive Pythagorean triples with $c \equiv 5 \pmod{8}$ and $c \le 720{,}000$, i.e. **`99.920%`**, including `42,640` triples where neither $b$ nor $c$ is a prime power);
  - **Theorem 1.2 (`chal_thm2_omega_b_le_two_terai`)**: complete resolution for **all** $\omega(b) \le 2$ ($b = p^\alpha q^\beta$, arbitrary composite $c \equiv 5 \pmod{8}$), strictly generalizing Keskin–Şiar (2021) and Cao–Dong's prime-power-leg branch ($\omega(b) = 1$), and settling all non-prime-power adjacent-leg triples $m - n = 1$ with $\omega(b) = 2$ and $\omega(c) \ge 2$ (such as $(220, 21, 221)$) as well as higher-power legs such as $(7788, 875, 7837)$;
  - **Theorem 1.3 (`chal_thm3_composite_c_unbounded_omega_b_terai`)**: complete resolution for two-prime-power composite hypotenuses $c = q_1^{\gamma_1} q_2^{\gamma_2} \equiv 5 \pmod{8}$ with primitive factor representations $q_1^{\gamma_1} = u_1^2 + v_1^2$, $q_2^{\gamma_2} = u_2^2 + v_2^2$ satisfying $\gcd(u_1^2 - v_1^2, u_2 v_2) = \gcd(u_2^2 - v_2^2, u_1 v_1) = 1$ and Gaussian-product odd leg $b = |(u_1^2 - v_1^2)(u_2^2 - v_2^2) - (2u_1 v_1)(2u_2 v_2)|$, with **no upper-bound hypothesis on $\omega(b)$** (illustrated on the explicit infinite subfamily $c_s = 5 \cdot 17^{2s+1} \equiv 5 \pmod{8}$ for all $s \ge 0$, reaching $\omega(b_s) = 6, 7$ at $2s+1 = 11, 15$, alongside $(1860, 3619, 4069)$ with $\omega(b)=3$, $(93660, 187891, 209941)$ with $\omega(b)=4$, and $(1416420, 975821, 1720021)$ with $\omega(b)=5$);
  - **Corollary 1.4 (`chal_cor4_prime_power_c_terai`)**: complete resolution for all prime-power hypotenuses $c = q^\gamma \equiv 5 \pmod{8}$ (no restriction on $\omega(b)$), which **jointly with Theorem 1.2** recovers and strictly generalizes both branches of Cao and Dong (1998).

**中文摘要**：本仓库提供论文《斜边 $c \equiv 5 \pmod{8}$ 本原勾股数组的寺井猜想（Terai's Conjecture）：根基障碍判据、任意素因子数无穷族与 Lean 4 形式化证明》的全套零外部依赖 `Lean 4 (v4.37.1)` 形式化工程（共 `10` 个 `.lean` 模块、`5,944` 行，仅依赖核心 `Init`，零自定义公理，零 `Lean.ofReduceBool`）与独立 Python 精确整数核验脚本。其中 `7` 条代数与数论核心定理（$\mathbb{Z}[\zeta_8]$ 二次互反第二补充律与无 $\omega(b), \omega(c)$ 限制下的全局指数锁 $y \equiv z \equiv 2 \pmod{4}$、$y=2$ 与 $z=2$ 唯一性、在根基非退化前提 `RadicalNonDegenerate b c` 下对 $z=6$ 基于 $3v^2 - u^2 = 2$ 费马–佩尔无穷递降的无条件排除、奇素数幂平方夹逼引理 $p^{2t}+1 \ne p^{2\alpha}+Y^2$、全体 $\omega(b) \le 2$ 族以及满足交叉互素与高斯乘积奇直角边条件 $b = |(u_1^2-v_1^2)(u_2^2-v_2^2) - (2u_1 v_1)(2u_2 v_2)|$ 且对 $\omega(b)$ 不设上界假设的复合斜边 $c = q_1^{\gamma_1} q_2^{\gamma_2}$ 族的根基非退化性）在纯内核中 100% 无条件证毕；`4` 条全局唯一解主定理（含联合恢复并严格推广曹珍富–董晓蕾 1998 两个分支的定理 1.2 与推论 1.4）则通过纯命题参数 `BHVLucas4kSpec` 显式隔离经同行评审的 Bilu–Hanrot–Voutier (2001, *Crelle's Journal*) 卢卡斯本原素因子定理（仅用于绝无缺陷对的奇指标 $k \ge 5, 4k \ge 20$），严格零未审稿预印本依赖。全部内容均经人类作者（Wenhan Xie）逐行核验与完整理解。

---

## Repository Structure & Lean 4 Module Map (`5,944` Lines)

| File / Directory | Lines | Mathematical & Verification Content |
|---|---:|---|
| `TeraiConjecture/Basic.lean` | 1,323 | Gaussian integers $\mathbb{Z}[i]$, norm $a^2+b^2$, centered Euclidean division, Bézout GCD, UFD coprime $k$-th power extraction, primitive Pythagorean parameterization, Mordell's odd-power factorization, universal leg dominance $c < b^2$. |
| `TeraiConjecture/QuadraticSupplement.lean` | 1,149 | Eighth-cyclotomic ring $\mathbb{Z}[\zeta_8]$, Frobenius identity $(\zeta_8 - \zeta_8^3)^p \equiv -(\zeta_8 - \zeta_8^3) \pmod{p}$ for $p \equiv 3, 5 \pmod{8}$, Gauss's second supplement for $2$, and **Theorem 2.1** (`terai_parity_lock_5mod8`). |
| `TeraiConjecture/DiagonalAndLucas.lean` | 1,212 | Integer Lucas sequence $U_n(P, Q)$, Binet identity in $\mathbb{Z}[i]$, odd-power alternating sum factorization, **Theorem 3.1** (`terai_diagonal_lucas_reduction`), **Propositions 3.2(1)–(2)** ($y=2, z=2$), **Proposition 3.2(3)** ($z=6$ Fermat–Pell descent under `RadicalNonDegenerate b c`), and **Proposition 3.2(4)** ($b \mid k$ lock). |
| `TeraiConjecture/RadicalFamilies.lean` | 1,532 | **Lemma 4.1** (`odd_prime_pow_sq_squeeze`), **Proposition 4.2** (`radical_nondegenerate_omega_b_le_two` for all $b = p^\alpha q^\beta$), split-prime factorization in $\mathbb{Z}[i]$, **Proposition 4.3** ($\omega(c)=1$), and **Proposition 4.4** (Gaussian-product leg $b = |(u_1^2-v_1^2)(u_2^2-v_2^2) - (2u_1 v_1)(2u_2 v_2)|$ for cross-coprime $c = q_1^{\gamma_1} q_2^{\gamma_2}$, no upper bound on $\omega(b)$). |
| `TeraiConjecture/MainTheorems.lean` | 178 | `BHVLucas4kSpec` and pure-kernel assembly of **Theorem 1.1**, **Theorem 1.2**, **Theorem 1.3**, and **Corollary 1.4**. |
| `Challenge.lean` / `Solution.lean` | 489 | Self-contained zero-import statement contract (`205` lines, `< 11 KiB`, zero `/`, `%`, or `Nat` `-`) and pure-kernel proofs (`284` lines; `[propext, Classical.choice, Quot.sound]` only) aligned with `comparator.json` and `formalization.yaml`. |
| `TeraiConjecture.lean` / `Main.lean` / `AuditAxioms.lean` | 61 | Top-level barrel module (`7` lines), executable sanity runner (`22` lines), and `#print axioms` audit script (`32` lines). |
| `verification/` | — | Standalone exact big-integer Python audit suite `verify_terai_conjecture.py` (`57,302` primitive Pythagorean triples up to $c \le 720{,}000$). |
| `paper/` | — | Pure `pdfLaTeX` manuscript `main.tex` and compiled `terai_conjecture_5mod8.pdf`. |

---

## One-Command Reproduction

Requires only [`elan` / `Lean 4 v4.37.1`](https://lean-lang.org/install/) (automatically selected via `lean-toolchain`; zero external packages downloaded):

```bash
# 1. Compile all 5,944 lines of Lean 4 proofs and Challenge/Solution targets
lake build

# 2. Run the standalone executable sanity check
lake exe teraiconjecture

# 3. Audit the exact kernel axiom footprint of all 11 Challenge/Solution theorems
lake env lean AuditAxioms.lean

# 4. Run the independent Python exact-integer verification suite
python verification/verify_terai_conjecture.py
```

---

## Kernel Axiom Audit (`#print axioms`) & Provenance

- All `11` theorems in `Solution.lean` (`chal_thm_parity_lock_5mod8` through `chal_cor4_prime_power_c_terai`) and all internal core theorems in `TeraiConjecture/` depend **solely** on Lean's three standard logical axioms `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom `axiom` declarations).
- `.github/workflows/palomar-preflight.yml` is pre-configured to replay `Challenge.lean` and `Solution.lean` against `comparator.json` across Palomar's triple-kernel sandbox (`Lean 4.37.1`, `con-ron`, and `nanoda`).
- **Human Understanding & Scholarly Responsibility**: All parts of this contribution—including all mathematical definitions, deductive arguments, explicit hypothesis specification (`BHVLucas4kSpec`), formal theorem statements, verification scripts, and manuscript text—have been checked and understood line-by-line by the human author (`Wenhan Xie`), who assumes full and sole scholarly responsibility.

---

## License & Citation

- **Lean 4 Code & Verification Scripts**: [MIT License](LICENSE).
- **Mathematical Manuscript (`paper/`)**: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
- See [`CITATION.cff`](CITATION.cff) and [`formalization.yaml`](formalization.yaml) for machine-readable metadata.
