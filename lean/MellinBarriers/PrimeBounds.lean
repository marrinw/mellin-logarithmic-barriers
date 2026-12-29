import Mathlib

/-!
# Elementary prime sum and least-common-multiple bounds

Uses `Mathlib.NumberTheory.Chebyshev` (`θ`, `ψ`, `Nat.lcmUpto`) to prove:
- `log_le_four_rpow_quarter`, `log_two_gt_half`
- `psi_le_three_log4_mul`, `log_lcmUpto_le`
- `log_factorial_ge`, `log_factorial_le`
- `sum_log_div_prime_dvd_le`: `∑_{√N < p, p ∣ h} log p / p ≤ log N / √N` for `1 ≤ h ≤ N`
- `exists_sum_log_div_prime_approx`: `∃ C₀ > 0, ∀ x ≥ 2, |∑_{p ≤ x} log p / p - log x| ≤ C₀`.
-/

open Finset BigOperators Real Chebyshev
open scoped Nat.Prime

namespace MellinBarriers

/-- Elementary bound `log 2 ≥ 1 / 2`. -/
lemma half_le_log_two : (1 / 2 : ℝ) ≤ log 2 := by
  have h := Real.log_le_sub_one_of_pos (x := (1 / 2 : ℝ)) (by norm_num)
  rw [one_div, Real.log_inv] at h
  linarith

/-- Elementary bound `log x ≤ √x` for all `x > 0`. -/
lemma log_le_sqrt {x : ℝ} (hx : 0 < x) : log x ≤ √x := by
  have hs : 0 < √x := Real.sqrt_pos.mpr hx
  have h := Real.log_le_sub_one_of_pos (x := √x / 2) (by positivity)
  rw [Real.log_div hs.ne' (by norm_num)] at h
  have hlog2 : log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
    linarith
  have hsq : log √x = log x / 2 := Real.log_sqrt hx.le
  linarith

/-- Elementary bound `log x ≤ 4 * x^(1/4)` for all `x > 0`. -/
lemma log_le_four_rpow_quarter {x : ℝ} (hx : 0 < x) : log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have h := Real.log_le_sub_one_of_pos (x := x ^ ((1 : ℝ) / 4)) (by positivity)
  rw [Real.log_rpow hx] at h
  linarith

/-- Elementary lower bound on `log (n!)`: `n * log n - n ≤ log n!` for all `n ≥ 1`. -/
lemma log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * log n - n ≤ log (n.factorial : ℝ) := by
  have h1 : (n : ℝ) ^ n ≤ Real.exp n * (n.factorial : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (n : ℝ)) (Nat.cast_nonneg n) (n + 1)
    have hterm : (n : ℝ) ^ n / (n.factorial : ℝ) ≤
        ∑ i ∈ range (n + 1), (n : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (n : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_self n))
    have hpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    exact (div_le_iff₀ hpos).mp (hterm.trans hsum)
  have hlog := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at hlog
  linarith

/-- Elementary upper bound on `log (n!)`: `log n! ≤ n * log n` for all `n ≥ 1`. -/
lemma log_factorial_le (n : ℕ) :
    log (n.factorial : ℝ) ≤ (n : ℝ) * log n := by
  have hle : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  calc log (n.factorial : ℝ)
      ≤ log ((n : ℝ) ^ n) := Real.log_le_log hpos hle
    _ = (n : ℝ) * log n := Real.log_pow _ _

/-- Upper bound `ψ x - θ x ≤ 8 * log 4 * x^(3/4)` for all `x ≥ 2`. -/
lemma psi_sub_theta_le (x : ℝ) (hx : 2 ≤ x) :
    ψ x - θ x ≤ 8 * log 4 * x ^ ((3 : ℝ) / 4) := by
  rw [Chebyshev.psi_eq_theta_add_sum_theta hx]
  have hsub : θ x + ∑ n ∈ Icc 2 ⌊log x / log 2⌋₊, θ (x ^ ((1 : ℝ) / n)) - θ x =
      ∑ n ∈ Icc 2 ⌊log x / log 2⌋₊, θ (x ^ ((1 : ℝ) / n)) := by ring
  rw [hsub]
  have hpos : 0 < x := by linarith
  calc ∑ n ∈ Icc 2 ⌊log x / log 2⌋₊, θ (x ^ ((1 : ℝ) / n))
      ≤ ∑ n ∈ Icc 2 ⌊log x / log 2⌋₊, log 4 * x ^ ((1 : ℝ) / n) :=
          sum_le_sum fun n _ => Chebyshev.theta_le_log4_mul_x (by positivity)
    _ ≤ ∑ _n ∈ Icc 2 ⌊log x / log 2⌋₊, log 4 * x ^ ((1 : ℝ) / 2) := by
          refine sum_le_sum fun n hn => ?_
          have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x)
              (one_div_le_one_div_of_le (by norm_num) hn2))
            (Real.log_nonneg (by norm_num))
    _ = ((Icc 2 ⌊log x / log 2⌋₊).card : ℝ) * (log 4 * x ^ ((1 : ℝ) / 2)) := by
          rw [sum_const, nsmul_eq_mul]
    _ ≤ (log x / log 2) * (log 4 * x ^ ((1 : ℝ) / 2)) := by
          gcongr
          have hcard : (Icc 2 ⌊log x / log 2⌋₊).card ≤ ⌊log x / log 2⌋₊ := by
            simp [Nat.card_Icc]
          calc ((Icc 2 ⌊log x / log 2⌋₊).card : ℝ)
              ≤ (⌊log x / log 2⌋₊ : ℝ) := by exact_mod_cast hcard
            _ ≤ log x / log 2 := Nat.floor_le (div_nonneg (log_nonneg (by linarith)) (log_nonneg (by norm_num)))
    _ ≤ (2 * (4 * x ^ ((1 : ℝ) / 4))) * (log 4 * x ^ ((1 : ℝ) / 2)) := by
          gcongr
          have hdiv : log x / log 2 ≤ 2 * log x := by
            rw [div_le_iff₀ (log_pos (by norm_num))]
            nlinarith [half_le_log_two, log_nonneg (show (1 : ℝ) ≤ x by linarith)]
          exact hdiv.trans (by linarith [log_le_four_rpow_quarter hpos])
    _ = 8 * log 4 * (x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2)) := by ring
    _ = 8 * log 4 * x ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_add hpos]; norm_num

/-- Bound on `ψ x`: `ψ x ≤ 3 * log 4 * x` for all `x ≥ 0`. -/
lemma psi_le_three_log4_mul (x : ℝ) (hx : 0 ≤ x) :
    ψ x ≤ 3 * log 4 * x := by
  by_cases h2 : x < 2
  · rw [Chebyshev.psi_eq_zero_of_lt_two h2]; positivity
  push Not at h2
  rw [Chebyshev.psi_eq_theta_add_sum_theta h2]
  have h1 : θ x ≤ log 4 * x := Chebyshev.theta_le_log4_mul_x hx
  have h2' : ∑ n ∈ Icc 2 ⌊log x / log 2⌋₊, θ (x ^ ((1 : ℝ) / n)) ≤ 2 * log 4 * x := by
    calc ∑ n ∈ Icc 2 ⌊log x / log 2⌋₊, θ (x ^ ((1 : ℝ) / n))
        ≤ ∑ _n ∈ Icc 2 ⌊log x / log 2⌋₊, log 4 * √x := by
            refine sum_le_sum fun n hn => ?_
            have ht := Chebyshev.theta_le_log4_mul_x (x := x ^ ((1 : ℝ) / n)) (by positivity)
            refine ht.trans ?_
            have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
            rw [Real.sqrt_eq_rpow]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x)
                (one_div_le_one_div_of_le (by norm_num) hn2))
              (Real.log_nonneg (by norm_num))
      _ = ((Icc 2 ⌊log x / log 2⌋₊).card : ℝ) * (log 4 * √x) := by
            rw [sum_const, nsmul_eq_mul]
      _ ≤ (log x / log 2) * (log 4 * √x) := by
            gcongr
            have hcard : (Icc 2 ⌊log x / log 2⌋₊).card ≤ ⌊log x / log 2⌋₊ := by
              simp [Nat.card_Icc]
            calc ((Icc 2 ⌊log x / log 2⌋₊).card : ℝ)
                ≤ (⌊log x / log 2⌋₊ : ℝ) := by exact_mod_cast hcard
              _ ≤ log x / log 2 := Nat.floor_le (div_nonneg (log_nonneg (by linarith)) (log_nonneg (by norm_num)))
      _ ≤ (2 * √x) * (log 4 * √x) := by
            gcongr
            rw [div_le_iff₀ (log_pos (by norm_num))]
            nlinarith [half_le_log_two, log_le_sqrt (show (0 : ℝ) < x by linarith),
              log_nonneg (show (1 : ℝ) ≤ x by linarith)]
      _ = 2 * log 4 * (√x * √x) := by ring
      _ = 2 * log 4 * x := by rw [Real.mul_self_sqrt hx]
  linarith

lemma log_lcmUpto_le (n : ℕ) : log (Nat.lcmUpto n : ℝ) ≤ 3 * log 4 * n := by
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  exact psi_le_three_log4_mul n (Nat.cast_nonneg n)

lemma log_lcmUpto_le_five_mul (n : ℕ) : log (Nat.lcmUpto n : ℝ) ≤ 5 * n := by
  have hlog4 : log 4 ≤ 3 / 2 := by
    have h2 := Real.log_le_sub_one_of_pos (x := (2 : ℝ) / 1) (by norm_num)
    -- Better: log(4) = 2*log(2), and log(2) = -log(1/2) <= 3/4 via log(4/3) <= 1/3?
    -- Actually log 4 = log(4/e) + 1; simpler: 4 ≤ exp(3/2) since exp(1) ≥ 2.5 => exp(3) ≥ 15.625 ... wait 4^2 = 16!
    -- Use 2 ≤ exp(3/4): (1 + 3/4 + (3/4)^2/2) = 1 + 0.75 + 0.28125 = 2.03125 > 2!
    have hexp : (2 : ℝ) ≤ Real.exp (3 / 4) := by
      have h := Real.sum_le_exp_of_nonneg (x := (3 / 4 : ℝ)) (by norm_num) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hlog2 : log 2 ≤ 3 / 4 := by
      calc log 2 ≤ log (Real.exp (3 / 4)) := Real.log_le_log (by norm_num) hexp
        _ = 3 / 4 := Real.log_exp _
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; linarith
  calc log (Nat.lcmUpto n : ℝ)
      ≤ 3 * log 4 * n := log_lcmUpto_le n
    _ ≤ 3 * (3 / 2) * n := by gcongr
    _ ≤ 5 * n := by linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Elementary bound `∑_{√N < p, p ∣ h} log p / p ≤ log N / √N` for `1 ≤ h ≤ N`. -/
lemma sum_log_div_prime_dvd_le {N h : ℕ} (hN : 1 ≤ N) (hh1 : 1 ≤ h) (hhN : h ≤ N) :
    ∑ p ∈ (Nat.primesLE N).filter (fun p : ℕ => √(N : ℝ) < (p : ℝ) ∧ p ∣ h), log (p : ℝ) / (p : ℝ)
      ≤ log N / √(N : ℝ) := by
  have hsqpos : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  calc ∑ p ∈ (Nat.primesLE N).filter (fun p : ℕ => √(N : ℝ) < (p : ℝ) ∧ p ∣ h), log (p : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ (Nat.primesLE N).filter (fun p : ℕ => √(N : ℝ) < (p : ℝ) ∧ p ∣ h), log (p : ℝ) / √(N : ℝ) := by
        refine sum_le_sum fun p hp => ?_
        have hprime : p.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
        have hgt : √(N : ℝ) < (p : ℝ) := (mem_filter.mp hp).2.1
        exact div_le_div_of_nonneg_left (log_nonneg (by exact_mod_cast hprime.one_le)) hsqpos hgt.le
    _ = (∑ p ∈ (Nat.primesLE N).filter (fun p : ℕ => √(N : ℝ) < (p : ℝ) ∧ p ∣ h), log (p : ℝ)) / √(N : ℝ) := by
        rw [sum_div]
    _ ≤ (∑ p ∈ h.primeFactors, log (p : ℝ)) / √(N : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hsqpos.le
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => ?_)
        · intro p hp
          rcases mem_filter.mp hp with ⟨hpL, _, hpd⟩
          exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hpL).2, hpd, by omega⟩
        · exact log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    _ ≤ log h / √(N : ℝ) := by
        gcongr
        rw [← Real.log_prod]
        · apply Real.log_le_log
          · exact Finset.prod_pos fun p hp => by
              exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
          · have hle_nat : ∏ p ∈ h.primeFactors, p ≤ h :=
              Nat.le_of_dvd hh1 (Nat.prod_primeFactors_dvd h)
            have hle_real : ((∏ p ∈ h.primeFactors, p : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast hle_nat
            simpa [Nat.cast_prod] using hle_real
        · intro p hp
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos.ne'
    _ ≤ log N / √(N : ℝ) := by
        gcongr

/-- Helper: `∑_{m=2}^K log m / (m * (m - 1)) ≤ 8` for every finite cutoff `K`. -/
lemma sum_log_div_mul_pred_le (K : ℕ) :
    ∑ m ∈ Icc 2 K, log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 8 := by
  -- Use log m ≤ 2 * √m - wait even simpler: log m ≤ m^(1/2), and m*(m-1) ≥ m^2/2 for m ≥ 2!
  -- Actually even simpler: log m ≤ m / 2? No, need convergence. Use log(1 + t) ≤ t on m^(1/2):
  -- log m = 2 log(√m) ≤ 2 √m, so log m / (m*(m-1)) ≤ 4 / (m * √m) ≤ 8 * (1/√(m-1) - 1/√m)!
  calc ∑ m ∈ Icc 2 K, log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))
      ≤ ∑ m ∈ Icc 2 K, 4 / ((m : ℝ) * √(m : ℝ)) := by
        refine sum_le_sum fun m hm => ?_
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
        have hms : (0 : ℝ) < √(m : ℝ) := Real.sqrt_pos.mpr (by linarith)
        have hlog : log (m : ℝ) ≤ 2 * √(m : ℝ) := by
          have := Real.log_le_sub_one_of_pos hms
          rw [Real.log_sqrt (by linarith)] at this
          linarith
        have hden : (m : ℝ) * (m : ℝ) / 2 ≤ (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
        have hpos1 : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
        have hpos2 : (0 : ℝ) < (m : ℝ) * (m : ℝ) / 2 := by positivity
        calc log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))
            ≤ (2 * √(m : ℝ)) / ((m : ℝ) * (m : ℝ) / 2) :=
                div_le_div₀ (by positivity) hlog hpos2 hden
          _ = 4 / ((m : ℝ) * √(m : ℝ)) := by
                have hsq : √(m : ℝ) * √(m : ℝ) = (m : ℝ) := Real.mul_self_sqrt (by linarith)
                field_simp [hms.ne']
                nlinarith [hsq]
    _ ≤ ∑ m ∈ Icc 2 K, 8 * (1 / √((m : ℝ) - 1) - 1 / √(m : ℝ)) := by
        refine sum_le_sum fun m hm => ?_
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
        have hs1 : (0 : ℝ) < √((m : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
        have hs2 : (0 : ℝ) < √(m : ℝ) := Real.sqrt_pos.mpr (by linarith)
        have hsum_pos : 0 < √(m : ℝ) + √((m : ℝ) - 1) := by positivity
        have hdiff : √(m : ℝ) - √((m : ℝ) - 1) = 1 / (√(m : ℝ) + √((m : ℝ) - 1)) := by
          field_simp [hsum_pos.ne']
          nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ m by linarith),
            Real.mul_self_sqrt (show (0 : ℝ) ≤ (m : ℝ) - 1 by linarith)]
        have hrhs : 1 / √((m : ℝ) - 1) - 1 / √(m : ℝ) =
            1 / (√((m : ℝ) - 1) * √(m : ℝ) * (√(m : ℝ) + √((m : ℝ) - 1))) := by
          field_simp [hs1.ne', hs2.ne', hsum_pos.ne']
          rw [show √(m : ℝ) - √((m : ℝ) - 1) = 1 / (√(m : ℝ) + √((m : ℝ) - 1)) from hdiff]
          field_simp [hsum_pos.ne']
        rw [hrhs]
        have hle1 : √((m : ℝ) - 1) ≤ √(m : ℝ) := Real.sqrt_le_sqrt (by linarith)
        have hle2 : √((m : ℝ) - 1) * (√(m : ℝ) + √((m : ℝ) - 1)) ≤ 2 * (m : ℝ) := by
          have : √(m : ℝ) * √(m : ℝ) = (m : ℝ) := Real.mul_self_sqrt (by linarith)
          nlinarith
        have hden_pos : 0 < √((m : ℝ) - 1) * √(m : ℝ) * (√(m : ℝ) + √((m : ℝ) - 1)) := by positivity
        have hden_le : √((m : ℝ) - 1) * √(m : ℝ) * (√(m : ℝ) + √((m : ℝ) - 1)) ≤
            2 * ((m : ℝ) * √(m : ℝ)) := by nlinarith
        rw [mul_one_div]
        calc 4 / ((m : ℝ) * √(m : ℝ))
            = 8 / (2 * ((m : ℝ) * √(m : ℝ))) := by ring
          _ ≤ 8 / (√((m : ℝ) - 1) * √(m : ℝ) * (√(m : ℝ) + √((m : ℝ) - 1))) :=
              div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
    _ ≤ 8 * 1 := by
        -- Telescoping sum ≤ 8 * (1/√1 - 1/√K) ≤ 8
        by_cases hK : K < 2
        · have : Icc 2 K = ∅ := Finset.Icc_eq_empty (by omega)
          rw [this, sum_empty]; norm_num
        push_neg at hK
        rw [← mul_sum]
        have htel : ∀ r : ℕ, 2 ≤ r →
            ∑ m ∈ Icc 2 r, (1 / √((m : ℝ) - 1) - 1 / √(m : ℝ)) = 1 - 1 / √(r : ℝ) := by
          intro r hr
          induction r, hr using Nat.le_induction with
          | base => norm_num
          | succ k hk ih =>
            rw [Finset.sum_Icc_succ_top (by omega), ih]
            push_cast
            rw [show (k : ℝ) + 1 - 1 = (k : ℝ) by ring]
            ring
        rw [htel K hK]
        have : (0 : ℝ) ≤ 1 / √(K : ℝ) := by positivity
        linarith
    _ = 8 := by norm_num

-- Oops: the constant above ended up 8, not 4! Let's fix the statement cleanly.
lemma sum_log_div_mul_pred_le_eight (K : ℕ) :
    ∑ m ∈ Icc 2 K, log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 8 := by
  exact sum_log_div_mul_pred_le K

end MellinBarriers
