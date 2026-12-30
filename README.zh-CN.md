# Logarithmic Survival and Divisibility Obstructions for Double-Pole Mellin Integrals

[English](README.md) · [英文 TeX 原稿](paper/main.tex) · [参考文献](paper/references.bib) · [TeX 编译预览](paper/main.pdf) · [Lean 入口](lean/MellinBarriers.lean) · [公理审计](lean/audit.log)

研究对象为满足 $`\sum_{i,j} c_{ij}=0`$ 的整数矩阵 $`(c_{ij})_{1\le i,j\le N}`$ 所对应的双极点有理函数 $`R(x)=\sum_{i,j} c_{ij}/((x+i)(x+j))=\sum_i(e_i/(x+i)+d_i/(x+i)^2)`$ 、总双极点质量 $`Q=\sum_i d_i`$ 、素对数系数 $`B_p`$ 以及加权绝对 Mellin 积分 $`M_h=\int_0^\infty(1+\lfloor x/h\rfloor)\lvert R(x)\rvert\,dx`$ （ $`1\le h\le N`$ ）。论文给出三条关于对数消去的定理，其中两条积分估计均不限制矩阵系数的大小。

1. **角点零点整除与对称族消失（定理 1.1）。** 在整数网格 $`h=1`$ 上，若 $`P(u,v)=(1-u)^a(1-v)^b R_0(u,v)\in\mathbb{Z}[u,v]`$ 的偏次数不超过 $`D`$ ，则对每个素数 $`p>\sqrt D`$ 有 $`Q-pB_p\in p^{\lfloor a/p\rfloor+\lfloor b/p\rfloor}\mathbb{Z}_{(p)}`$ （对总重数 $`\nu`$ 有 $`p^{\max(0,\lfloor\nu/p\rfloor-1)}\mathbb{Z}_{(p)}`$ ）。对经典对称族 $`\sum_{n=M}^U w_n[u(1-u)v(1-v)]^n`$ （ $`w_n\in\mathbb{Z}`$ ， $`M\le U\le CM`$ ， $`\lvert w_n\rvert\le e^{cM}`$ ），精确对数消去迫使充分大的 $`M`$ 满足 $`Q=0`$ 。
2. **整数网格 Mellin 下界（定理 1.2）。** 对充分大的 $`N`$ ，在 $`h=1`$ 时，若 $`Q\ne0`$ 且对所有素数 $`p\le N`$ 有 $`B_p=0`$ ，则 $`M_1\ge\exp(-C N\log\log N/\log N)`$ 。
3. **分数网格上的存活对数（定理 1.3）。** 固定 $`\eta>0`$ 。对充分大的 $`N`$ ，在互补剩余类对称条件 $`E_h=0, E_a=E_{h-a}`$ 下，若 $`1\le h\le N`$ 、 $`Q\ne0`$ 且 $`M_h\le e^{-\eta N}`$ ，则至少有 $`c_\eta N/\log N`$ 个满足 $`\alpha N<p\le\beta N`$ 且 $`p\nmid h`$ 的素数具有 $`B_p\ne0`$ 。

上述问题源于 Sondow 型欧拉常数 $`\gamma`$ 积分判据（本文仅在引言 1.1 节将其作为动机背景提及）。本文只证明结构性障碍，不证明也不否定欧拉常数 $`\gamma`$ 的无理性。

作者为 **GPT-6.3 Astra and Gemini Neon**。

## Lean 覆盖范围

**定理 1.1、1.2、1.3 及其定号推论、以及全部支撑引理（2.2、2.3、2.4、2.5、4.1、5.1）均已在 Lean 4（v4.37.1 / Mathlib）中无条件形式化。** 全部 9 个模块编译通过，零 `sorry`、零 `admit`、零自定义公理；[audit.log](lean/audit.log) 对 42 项核心声明完成公理审计，仅依赖 `propext`、`Classical.choice`、`Quot.sound`。引言动机部分的积分展开恒等式（命题 2.1）在正文中给出解析证明，未在 Lean 中形式化。

| 正文 | Lean 模块 | 关键声明 |
|---|---|---|
| 矩阵数据、部分分式、 $`\lambda(1)=\lambda(X)=0`$ | [Defs.lean](lean/MellinBarriers/Defs.lean) | `sum_poleCoeff`, `ratFun_eq_partial_fractions` |
| Chebyshev、 $`\ell_k`$ 、阶乘与素因子上界 | [PrimeBounds.lean](lean/MellinBarriers/PrimeBounds.lean) | `log_factorial_ge`, `log_lcmUpto_le_five_mul`, `sum_log_div_prime_dvd_le` |
| 初等 Mertens 界（ $`C_0=10`$ ） | [Mertens.lean](lean/MellinBarriers/Mertens.lean) | `abs_sum_log_div_prime_sub_log_nat`, `abs_sum_log_div_prime_sub_log_real` |
| 泛函整性、周期有限差分与 Newton 导数 | [FiniteDiff.lean](lean/MellinBarriers/FiniteDiff.lean) | `lamPoly_binom_int`, `abs_lamPoly_pow_ge`, `fwdDiffZ_periodic_dvd`, `newtonPoly_deriv_memLocPow` |
| 移位 Legendre 正交性、ODE 与系数界 | [Legendre.lean](lean/MellinBarriers/Legendre.lean) | `abs_shiftedLegendre_le_one`, `coeff_bound_legendre`, `eval_bound_legendre_one` |
| 角点零点整除（定理 1.1(1)） | [CornerZeros.lean](lean/MellinBarriers/CornerZeros.lean) | `corner_moment_dvd`, `corner_zero_divisibility` |
| 总重数整除与对称族消失（定理 1.1） | [CornerVanishing.lean](lean/MellinBarriers/CornerVanishing.lean) | `total_order_divisibility`, `sondow_symmetric_divisibility`, `sondow_symmetric_vanishing` |
| 分数网格素数同余（引理 4.1） | [FractionalCongruence.lean](lean/MellinBarriers/FractionalCongruence.lean) | `fractional_grid_congruence` |
| 引理 5.1、定理 1.2、定理 1.3 及定号推论 | [MainTheorems.lean](lean/MellinBarriers/MainTheorems.lean) | `abs_mass_le_exp_mul_mellin`, `mellin_ge_of_delta`, `neg_log_mellin_le`, `integer_grid_mellin_lower_bound`, `fractional_grid_surviving_logs` |

## 复现

在本目录运行：

```sh
(cd lean && lake exe cache get)
make proofs
make verify
make paper
```

- `make proofs` 构建全部 9 个模块并校验 [audit.log](lean/audit.log)（42 项声明）。
- `make verify` 运行 [verify_barriers.py](verify/verify_barriers.py) 进行有限算术与代数检查（记录见 [checks.log](verify/checks.log)）。
- `make paper` 编译 [paper/main.pdf](paper/main.pdf)。
