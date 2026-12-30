# Logarithmic Survival and Divisibility Obstructions for Double-Pole Mellin Integrals

**GPT-6.3 Astra and Gemini Neon**

[LaTeX source](paper/main.tex) · [Read the paper](paper/main.pdf) · [Bibliography](paper/references.bib) · [Lean proofs](lean/MellinBarriers.lean) · [Axiom audit](lean/audit.log) · [中文说明与验证范围](README.zh-CN.md)

For an integer matrix $`(c_{ij})_{1\le i,j\le N}`$ with $`\sum_{i,j} c_{ij}=0`$, consider the double-pole rational function

```math
R(x) = \sum_{i,j=1}^{N} \frac{c_{ij}}{(x+i)(x+j)} = \sum_{i=1}^{N}\left(\frac{e_i}{x+i} + \frac{d_i}{(x+i)^2}\right),
```

its double-pole mass $`Q=\sum_i d_i`$, the prime-logarithm coefficients $`B_p`$, and the weighted absolute Mellin integral $`M_h = \int_0^\infty (1+\lfloor x/h\rfloor)\lvert R(x)\rvert\,dx`$ ($`1\le h\le N`$). The paper proves three results on logarithmic cancellation. The two integral estimates are uniform in the size of the matrix entries.

1. **Corner-zero divisibility and symmetric vanishing (Theorem 1.1).** On the integer grid $`h=1`$, if $`P(u,v)=(1-u)^a(1-v)^b R_0(u,v)\in\mathbb{Z}[u,v]`$ has partial degree at most $`D`$, then every prime $`p>\sqrt D`$ satisfies $`Q-pB_p\in p^{\lfloor a/p\rfloor+\lfloor b/p\rfloor}\mathbb{Z}_{(p)}`$ (and $`p^{\max(0,\lfloor\nu/p\rfloor-1)}\mathbb{Z}_{(p)}`$ for total order $`\nu`$ at $`(1,1)`$). For the symmetric family $`\sum_{n=M}^U w_n[u(1-u)v(1-v)]^n`$ with integer weights, $`M\le U\le CM`$ and $`\lvert w_n\rvert\le e^{cM}`$, exact logarithmic cancellation forces $`Q=0`$ for all sufficiently large $`M`$.
2. **Integer-grid Mellin lower bound (Theorem 1.2).** For $`h=1`$ and sufficiently large $`N`$, exact logarithmic cancellation ($`B_p=0`$ for all primes $`p\le N`$) with $`Q\ne0`$ forces $`M_1\ge\exp(-C N\log\log N/\log N)`$ for an absolute constant $`C>0`$.
3. **Surviving logarithms on fractional grids (Theorem 1.3).** For fixed $`\eta>0`$ and sufficiently large $`N`$, under complementary residue symmetry $`E_h=0`$ and $`E_a=E_{h-a}`$, any exponential decay bound $`M_h\le e^{-\eta N}`$ with $`Q\ne0`$ and $`1\le h\le N`$ forces at least $`c_\eta N/\log N`$ primes $`p\in(\alpha N,\beta N]`$ with $`p\nmid h`$ to satisfy $`B_p\ne0`$.

These problems originate in Sondow-type integral criteria for Euler's constant $`\gamma`$ (discussed strictly as motivation in Section 1.1). The paper establishes structural obstructions only and does not prove or disprove the irrationality of $`\gamma`$.

## Scope of the formalization

**All three main theorems (1.1, 1.2, 1.3), both signed corollaries, and all supporting lemmas (2.2, 2.3, 2.4, 2.5, 4.1, 5.1) are proved unconditionally in Lean 4.** The nine modules in [`lean/MellinBarriers/`](lean/MellinBarriers/) build with zero `sorry`s, zero `admit`s, and zero custom axioms under Lean and Mathlib `v4.37.1`. The motivational integral expansion identities of Proposition 2.1 are proved analytically in `paper/main.tex` and are not formalized in Lean.

| Result | Lean module | Key entry points |
|---|---|---|
| Matrix data, partial fractions, $`\lambda(1)=\lambda(X)=0`$ | [Defs.lean](lean/MellinBarriers/Defs.lean) | `sum_poleCoeff`, `sum_mul_poleCoeff`, `lamPoly_one`, `lamPoly_X`, `ratFun_eq_partial_fractions` |
| Chebyshev, $`\ell_k`$, factorial, and prime-divisor bounds | [PrimeBounds.lean](lean/MellinBarriers/PrimeBounds.lean) | `log_factorial_ge`, `log_factorial_le`, `psi_le_three_log4_mul`, `log_lcmUpto_le_five_mul`, `sum_log_div_prime_dvd_le` |
| Elementary Mertens bound ($`C_0=10`$) | [Mertens.lean](lean/MellinBarriers/Mertens.lean) | `abs_sum_log_div_prime_sub_log_nat`, `abs_sum_log_div_prime_sub_log_real` |
| Functional integrality and periodic finite differences | [FiniteDiff.lean](lean/MellinBarriers/FiniteDiff.lean) | `lamPoly_binom_int`, `abs_lamPoly_pow_ge`, `fwdDiffZ_periodic_dvd`, `newtonPoly_sub_dvd`, `newtonPoly_deriv_memLocPow` |
| Shifted Legendre orthogonality, ODE, and bounds | [Legendre.lean](lean/MellinBarriers/Legendre.lean) | `abs_shiftedLegendre_le_one`, `integral_shiftedLegendre_mul_eq_zero`, `integral_shiftedLegendre_sq`, `coeff_bound_legendre`, `eval_bound_legendre_one` |
| Corner-zero divisibility (Theorem 1.1(1)) | [CornerZeros.lean](lean/MellinBarriers/CornerZeros.lean) | `corner_moment_dvd`, `corner_zero_divisibility` |
| Total-order divisibility & symmetric vanishing (Theorem 1.1) | [CornerVanishing.lean](lean/MellinBarriers/CornerVanishing.lean) | `total_order_divisibility`, `sondowPoly_mass`, `sondow_symmetric_divisibility`, `sondow_symmetric_vanishing` |
| Fractional-grid prime congruence (Lemma 4.1) | [FractionalCongruence.lean](lean/MellinBarriers/FractionalCongruence.lean) | `fractional_grid_congruence` |
| Lemma 5.1, Theorem 1.2, Theorem 1.3 & signed corollaries | [MainTheorems.lean](lean/MellinBarriers/MainTheorems.lean) | `invNumPoly_coeff_minimal`, `exists_minimal_moment`, `abs_mass_le_exp_mul_mellin`, `mellin_ge_of_delta`, `neg_log_mellin_le`, `integer_grid_mellin_lower_bound`, `integer_grid_signed_lower_bound`, `fractional_grid_surviving_logs`, `fractional_grid_signed_surviving_logs` |

Note that Lean proves the existential constants in explicit form (for instance, `exp (18 * N)` in `abs_mass_le_exp_mul_mellin`, `14` in `neg_log_mellin_le`, and `C = 25000` in `integer_grid_mellin_lower_bound`).

## Reproduce the results

Run the commands from the repository root. The Lean project pins Lean and Mathlib to `v4.37.1`. Building the paper requires pdfLaTeX, BibTeX, and the AMS packages. The arithmetic checks use only the Python 3.10+ standard library.

```sh
(cd lean && lake exe cache get)
make proofs
make verify
make paper
```

- `make proofs` builds `MellinBarriers`, regenerates [`lean/audit.log`](lean/audit.log) from [`lean/audit.lean`](lean/audit.lean), and runs [`verify/check_audit.py`](verify/check_audit.py) confirming 42 declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.
- `make verify` runs [`verify/verify_barriers.py`](verify/verify_barriers.py) and records finite numerical/algebraic checks in [`verify/checks.log`](verify/checks.log).
- `make paper` compiles [`paper/main.pdf`](paper/main.pdf) from `paper/main.tex` and `paper/references.bib`.
