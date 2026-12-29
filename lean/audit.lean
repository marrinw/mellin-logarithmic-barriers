import MellinBarriers

-- Core definitions and partial-fraction identities (Defs.lean)
#print axioms MellinBarriers.sum_poleCoeff
#print axioms MellinBarriers.sum_mul_poleCoeff
#print axioms MellinBarriers.lamPoly_one
#print axioms MellinBarriers.lamPoly_X
#print axioms MellinBarriers.ratFun_eq_partial_fractions

-- Elementary prime, lcm, and factorial bounds (PrimeBounds.lean & Mertens.lean)
#print axioms MellinBarriers.log_factorial_ge
#print axioms MellinBarriers.log_factorial_le
#print axioms MellinBarriers.psi_le_three_log4_mul
#print axioms MellinBarriers.log_lcmUpto_le
#print axioms MellinBarriers.log_lcmUpto_le_five_mul
#print axioms MellinBarriers.sum_log_div_prime_dvd_le
#print axioms MellinBarriers.abs_sum_log_div_prime_sub_log_nat
#print axioms MellinBarriers.abs_sum_log_div_prime_sub_log_real

-- Functional integrality and periodic finite differences (FiniteDiff.lean)
#print axioms MellinBarriers.lamPoly_binom_int
#print axioms MellinBarriers.abs_lamPoly_pow_ge
#print axioms MellinBarriers.fwdDiffZ_periodic_dvd
#print axioms MellinBarriers.newtonPoly_sub_dvd
#print axioms MellinBarriers.newtonPoly_deriv_memLocPow

-- Shifted Legendre polynomial inequality (Legendre.lean)
#print axioms MellinBarriers.abs_shiftedLegendre_le_one
#print axioms MellinBarriers.integral_shiftedLegendre_mul_eq_zero
#print axioms MellinBarriers.integral_shiftedLegendre_sq
#print axioms MellinBarriers.coeff_bound_legendre
#print axioms MellinBarriers.eval_bound_legendre_one

-- Theorem 1.1: Corner-zero divisibility and symmetric vanishing (CornerZeros.lean & CornerVanishing.lean)
#print axioms MellinBarriers.corner_moment_dvd
#print axioms MellinBarriers.corner_zero_divisibility
#print axioms MellinBarriers.total_order_divisibility
#print axioms MellinBarriers.sondowPoly_mass
#print axioms MellinBarriers.sondow_symmetric_divisibility
#print axioms MellinBarriers.sondow_symmetric_vanishing

-- Lemma 4.1: Fractional-grid prime congruence (FractionalCongruence.lean)
#print axioms MellinBarriers.fractional_grid_congruence

-- Lemma 5.1 & Theorems 1.2–1.3 (MainTheorems.lean)
#print axioms MellinBarriers.invNumPoly_coeff_minimal
#print axioms MellinBarriers.exists_minimal_moment
#print axioms MellinBarriers.integrableOn_absMellin
#print axioms MellinBarriers.abs_signedMellin_eq_absMellin
#print axioms MellinBarriers.abs_mass_le_exp_mul_mellin
#print axioms MellinBarriers.mellin_ge_of_delta
#print axioms MellinBarriers.neg_log_mellin_le
#print axioms MellinBarriers.complementary_one
#print axioms MellinBarriers.integer_grid_mellin_lower_bound
#print axioms MellinBarriers.integer_grid_signed_lower_bound
#print axioms MellinBarriers.fractional_grid_surviving_logs
#print axioms MellinBarriers.fractional_grid_signed_surviving_logs
