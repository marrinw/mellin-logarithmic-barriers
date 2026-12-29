import Mathlib
import MellinBarriers.PrimeBounds

/-!
# Elementary Mertens bound with explicit constant `C₀ = 10`

Proves, purely from `Chebyshev.theta_le_log4_mul_x`, `log_factorial_ge/le`,
and `sum_log_div_mul_pred_le` in `PrimeBounds.lean`, that for all real `x ≥ 2`,
`|∑ p ∈ primesLE ⌊x⌋₊, log p / p - log x| ≤ 10`.
-/

open Finset BigOperators Real Chebyshev
open scoped Nat.Prime

namespace MellinBarriers

/-- Factorization of `n!` as the sum of floors `∑_{r=1}^{log_p n} ⌊n / p^r⌋`. -/
lemma factorization_factorial_eq_sum (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (n.factorial).factorization p = ∑ r ∈ Icc 1 (Nat.log p n), n / p ^ r := by
  have hfac : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp]
  exact_mod_cast (by
    have h1 := multiplicity_factorial (p := p) (n := n) (b := Nat.log p n + 1) (Nat.lt_succ_self _)
    rw [show Ico 1 (Nat.log p n + 1) = Icc 1 (Nat.log p n) by
      ext r; simp only [mem_Ico, mem_Icc]; omega] at h1
    exact h1)

/-- Geometric sum bound `∑_{r=2}^K (1 / p^r) ≤ 1 / (p * (p - 1))` for `p ≥ 2`. -/
lemma sum_inv_pow_ge_two_le {p K : ℕ} (hp : 2 ≤ p) :
    ∑ r ∈ Icc 2 K, (1 : ℝ) / (p : ℝ) ^ r ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  by_cases hK : K < 2
  · rw [Finset.Icc_eq_empty (by omega), sum_empty]
    have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg p) hp1)
  push Not at hK
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have htel : ∀ M : ℕ, 2 ≤ M →
      ∑ r ∈ Icc 2 M, (1 : ℝ) / (p : ℝ) ^ r =
      (1 / ((p : ℝ) - 1)) * (1 / (p : ℝ) - 1 / (p : ℝ) ^ M) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      simp only [Icc_self, sum_singleton]
      field_simp [hp0, hp1]
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      rw [pow_succ]
      field_simp [hp0, hp1]; ring
  rw [htel K hK]
  have hp0_ne : (p : ℝ) ≠ 0 := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hpow_nonneg : (0 : ℝ) ≤ 1 / (p : ℝ) ^ K := by positivity
  calc (1 / ((p : ℝ) - 1)) * (1 / (p : ℝ) - 1 / (p : ℝ) ^ K)
      ≤ (1 / ((p : ℝ) - 1)) * (1 / (p : ℝ)) := by gcongr; linarith
    _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by field_simp [hp0_ne, hp1_pos.ne']

/-- Integer Mertens bound: for all `n ≥ 2`, `|∑_{p ≤ n} log p / p - log n| ≤ 9`. -/
theorem abs_sum_log_div_prime_sub_log_nat {n : ℕ} (hn : 2 ≤ n) :
    |∑ p ∈ Nat.primesLE n, log (p : ℝ) / (p : ℝ) - log (n : ℝ)| ≤ 9 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Expand `log (n!)` via prime factorization
  have hlog_fac : log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, ((n.factorial).factorization p : ℝ) * log (p : ℝ) := by
    have hpf : (n.factorial).primeFactors = Nat.primesLE n := by
      ext p
      simp only [Nat.mem_primeFactors, Nat.mem_primesLE, ne_eq, Nat.factorial_ne_zero, not_false_eq_true, and_true]
      exact ⟨fun ⟨hp, hd⟩ => ⟨hp.dvd_factorial.mp hd, hp⟩, fun ⟨hle, hp⟩ => ⟨hp, hp.dvd_factorial.mpr hle⟩⟩
    conv_lhs =>
      rw [show (n.factorial : ℝ) = ∏ p ∈ (n.factorial).primeFactors,
          (p : ℝ) ^ (n.factorial).factorization p by
        have hfp : ∏ p ∈ (n.factorial).primeFactors, p ^ (n.factorial).factorization p = n.factorial := by
          exact Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)
        exact_mod_cast hfp.symm]
    rw [Real.log_prod (fun p hp => pow_ne_zero _ (by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos.ne'))]
    rw [hpf]
    exact sum_congr rfl fun p _ => Real.log_pow _ _
  -- Split `factorization` into `r = 1` and `r ≥ 2`
  have hsplit : ∀ p ∈ Nat.primesLE n,
      ((n.factorial).factorization p : ℝ) =
        ((n / p : ℕ) : ℝ) + ∑ r ∈ Icc 2 (Nat.log p n), ((n / p ^ r : ℕ) : ℝ) := by
    intro p hp
    have hpr := Nat.mem_primesLE.mp hp
    have hlog1 : 1 ≤ Nat.log p n :=
      Nat.le_log_of_pow_le hpr.2.one_lt (by simpa using hpr.1)
    rw [factorization_factorial_eq_sum n hpr.2]
    have hIcc : Icc 1 (Nat.log p n) = insert 1 (Icc 2 (Nat.log p n)) := by
      ext r; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp
  have hfac_split : log (n.factorial : ℝ) =
      (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * log (p : ℝ)) +
      (∑ p ∈ Nat.primesLE n, (∑ r ∈ Icc 2 (Nat.log p n), ((n / p ^ r : ℕ) : ℝ)) * log (p : ℝ)) := by
    rw [hlog_fac, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [hsplit p hp, add_mul]
  -- Lower bound on the `r = 1` sum: `n * S - 2 * n ≤ ∑ ⌊n/p⌋ log p ≤ n * S`
  set S : ℝ := ∑ p ∈ Nat.primesLE n, log (p : ℝ) / (p : ℝ)
  have hr1_le : ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * log (p : ℝ) ≤ (n : ℝ) * S := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hpr := (Nat.mem_primesLE.mp hp).2
    have hlog0 : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast hpr.one_le)
    have hfl : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hpr.pos)]
      exact_mod_cast Nat.div_mul_le_self n p
    calc ((n / p : ℕ) : ℝ) * log (p : ℝ)
        ≤ ((n : ℝ) / (p : ℝ)) * log (p : ℝ) := mul_le_mul_of_nonneg_right hfl hlog0
      _ = (n : ℝ) * (log (p : ℝ) / (p : ℝ)) := by ring
  have hr1_ge : (n : ℝ) * S - 2 * (n : ℝ) ≤
      ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * log (p : ℝ) := by
    have hdiff : (n : ℝ) * S - ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * log (p : ℝ) ≤ θ (n : ℝ) := by
      rw [Chebyshev.theta_eq_sum_primesLE_log n, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine sum_le_sum fun p hp => ?_
      have hpr := (Nat.mem_primesLE.mp hp).2
      have hlog0 : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast hpr.one_le)
      have hlt : (n : ℝ) / (p : ℝ) - ((n / p : ℕ) : ℝ) ≤ 1 := by
        have h1 := Nat.lt_mul_div_succ n hpr.pos
        have h2 : (n : ℝ) ≤ (p : ℝ) * (((n / p : ℕ) : ℝ) + 1) := by
          exact_mod_cast h1.le
        have h3 : (n : ℝ) / (p : ℝ) ≤ ((n / p : ℕ) : ℝ) + 1 :=
          (div_le_iff₀ (by exact_mod_cast hpr.pos)).mpr (by linarith)
        linarith
      calc (n : ℝ) * (log (p : ℝ) / (p : ℝ)) - ((n / p : ℕ) : ℝ) * log (p : ℝ)
          = ((n : ℝ) / (p : ℝ) - ((n / p : ℕ) : ℝ)) * log (p : ℝ) := by ring
        _ ≤ 1 * log (p : ℝ) := mul_le_mul_of_nonneg_right hlt hlog0
        _ = log (p : ℝ) := one_mul _
    have htheta : θ (n : ℝ) ≤ 2 * (n : ℝ) := by
      have h1 := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) (by positivity)
      have hlog4 : log (4 : ℝ) ≤ 2 := by
        have hexp : (4 : ℝ) ≤ Real.exp 2 := by
          have := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 3
          norm_num [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        calc log 4 ≤ log (Real.exp 2) := Real.log_le_log (by norm_num) hexp
          _ = 2 := Real.log_exp _
      nlinarith
    linarith
  -- Upper bound on the `r ≥ 2` sum: `≤ 8 * n`
  have hr2_nonneg : 0 ≤ ∑ p ∈ Nat.primesLE n,
      (∑ r ∈ Icc 2 (Nat.log p n), ((n / p ^ r : ℕ) : ℝ)) * log (p : ℝ) :=
    sum_nonneg fun p hp => mul_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le))
  have hr2_le : ∑ p ∈ Nat.primesLE n,
      (∑ r ∈ Icc 2 (Nat.log p n), ((n / p ^ r : ℕ) : ℝ)) * log (p : ℝ) ≤ 8 * (n : ℝ) := by
    calc ∑ p ∈ Nat.primesLE n,
            (∑ r ∈ Icc 2 (Nat.log p n), ((n / p ^ r : ℕ) : ℝ)) * log (p : ℝ)
        ≤ ∑ p ∈ Nat.primesLE n,
            ((n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * log (p : ℝ) := by
            refine sum_le_sum fun p hp => ?_
            have hpr := (Nat.mem_primesLE.mp hp).2
            have hlog0 : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast hpr.one_le)
            refine mul_le_mul_of_nonneg_right ?_ hlog0
            calc ∑ r ∈ Icc 2 (Nat.log p n), ((n / p ^ r : ℕ) : ℝ)
                ≤ ∑ r ∈ Icc 2 (Nat.log p n), (n : ℝ) * ((1 : ℝ) / (p : ℝ) ^ r) := by
                    refine sum_le_sum fun r _ => ?_
                    rw [mul_one_div, le_div_iff₀ (pow_pos (by exact_mod_cast hpr.pos) r)]
                    exact_mod_cast Nat.div_mul_le_self n (p ^ r)
              _ = (n : ℝ) * ∑ r ∈ Icc 2 (Nat.log p n), (1 : ℝ) / (p : ℝ) ^ r :=
                    (Finset.mul_sum ..).symm
              _ ≤ (n : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
                    mul_le_mul_of_nonneg_left (sum_inv_pow_ge_two_le hpr.two_le) hn_pos.le
              _ = (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
      _ = (n : ℝ) * ∑ p ∈ Nat.primesLE n, log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
            rw [Finset.mul_sum]; exact sum_congr rfl fun p _ => by ring
      _ ≤ (n : ℝ) * ∑ m ∈ Icc 2 n, log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun m hm _ => ?_)
            · intro p hp
              have h := Nat.mem_primesLE.mp hp
              exact mem_Icc.mpr ⟨h.2.two_le, h.1⟩
            · have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
              have hlog0 : 0 ≤ log (m : ℝ) := log_nonneg (by linarith)
              exact div_nonneg hlog0 (by nlinarith)
      _ ≤ (n : ℝ) * 8 := mul_le_mul_of_nonneg_left (sum_log_div_mul_pred_le n) hn_pos.le
      _ = 8 * (n : ℝ) := by ring
  -- Combine with `n log n - n ≤ log n! ≤ n log n`
  have hfl := log_factorial_ge n (by omega)
  have hfu := log_factorial_le n
  have hup : (n : ℝ) * S - (n : ℝ) * log (n : ℝ) ≤ 2 * (n : ℝ) := by linarith
  have hlo : (n : ℝ) * log (n : ℝ) - (n : ℝ) * S ≤ 9 * (n : ℝ) := by linarith
  rw [abs_le]
  constructor <;> nlinarith

/-- Real Mertens bound: for all `x ≥ 2`, `|∑_{p ≤ x} log p / p - log x| ≤ 10`. -/
theorem abs_sum_log_div_prime_sub_log_real {x : ℝ} (hx : 2 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, log (p : ℝ) / (p : ℝ) - log x| ≤ 10 := by
  set n := ⌊x⌋₊
  have hn : 2 ≤ n := (Nat.le_floor_iff (by linarith)).mpr hx
  have hnat := abs_sum_log_div_prime_sub_log_nat hn
  have hdiff_nonneg : 0 ≤ log x - log (n : ℝ) := by
    have : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
    exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) this)
  have hdiff_le : log x - log (n : ℝ) ≤ 1 := by
    have hlt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    have hle : x ≤ 2 * (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    calc log x - log (n : ℝ) = log (x / (n : ℝ)) := (Real.log_div (by linarith) hn_pos.ne').symm
      _ ≤ log 2 := Real.log_le_log (by positivity) ((div_le_iff₀ hn_pos).mpr hle)
      _ ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)]
  rw [abs_le] at hnat ⊢
  constructor <;> linarith

end MellinBarriers
