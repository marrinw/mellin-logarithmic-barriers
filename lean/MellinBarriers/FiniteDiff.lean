import Mathlib
import MellinBarriers.Defs

/-!
# Shared finite-difference and binomial-polynomial valuation lemmas

This module supplies:
1. `binomPoly k` (`C(X, k) ∈ ℚ[X]`) and its evaluation/divided-difference integrality.
2. `lamPoly_binom_int`: `lcmUpto k * λ(C(X, k)) ∈ ℤ` and `λ(C(X, k)) = λ(X^k) / k!`.
3. `abs_lamPoly_pow_ge`: `k! / lcmUpto k ≤ |λ(X^k)|` when `λ(X^r) = 0` for `r < k`.
4. `fwdDiffZ_periodic_dvd`: for prime `p` and `p`-periodic `f : ℤ → ℤ` with `f i ≡ i [ZMOD p]`,
   `p ^ ⌈(j - 1) / (p - 1)⌉ ∣ Δ^j f(0)` for all `j ≥ 1`.
5. `newtonPoly_sub_dvd` and `newtonPoly_deriv_memLocPow`.
-/

open Finset BigOperators

namespace MellinBarriers

/-- Falling-factorial binomial polynomial `C(X, k) = (1/k!) ∏_{t=0}^{k-1} (X - t)` over `ℚ`. -/
noncomputable def binomPoly (k : ℕ) : Polynomial ℚ :=
  Polynomial.C ((k.factorial : ℚ)⁻¹) * ∏ t ∈ range k, (Polynomial.X - Polynomial.C (t : ℚ))

@[simp]
lemma binomPoly_zero : binomPoly 0 = 1 := by
  simp [binomPoly]

lemma binomPoly_natDegree_le (k : ℕ) : (binomPoly k).natDegree ≤ k := by
  unfold binomPoly
  have h1 : (Polynomial.C ((k.factorial : ℚ)⁻¹) *
      ∏ t ∈ range k, (Polynomial.X - Polynomial.C (t : ℚ))).natDegree ≤
      (∏ t ∈ range k, (Polynomial.X - Polynomial.C (t : ℚ))).natDegree :=
    Polynomial.natDegree_C_mul_le _ _
  have h2 : (∏ t ∈ range k, (Polynomial.X - Polynomial.C (t : ℚ))).natDegree ≤
      ∑ t ∈ range k, (Polynomial.X - Polynomial.C (t : ℚ)).natDegree :=
    Polynomial.natDegree_prod_le _ _
  have h3 : ∑ t ∈ range k, (Polynomial.X - Polynomial.C (t : ℚ)).natDegree ≤ ∑ _t ∈ range k, 1 :=
    Finset.sum_le_sum fun t _ =>
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have h4 : ∑ _t ∈ range k, 1 = k := by simp
  omega

lemma binomPoly_leading_term (k : ℕ) :
    (binomPoly k).coeff k = (k.factorial : ℚ)⁻¹ := by
  unfold binomPoly
  rw [Polynomial.coeff_C_mul]
  have hmonic : (∏ t ∈ range k, (Polynomial.X - Polynomial.C (t : ℚ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C (t : ℚ)
  have hdeg : (∏ t ∈ range k, (Polynomial.X - Polynomial.C (t : ℚ))).natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic (range k) (fun t => Polynomial.X - Polynomial.C (t : ℚ))
      fun t _ => Polynomial.monic_X_sub_C (t : ℚ)]
    have : ∀ t : ℕ, (Polynomial.X - Polynomial.C (t : ℚ)).natDegree = 1 := fun t =>
      Polynomial.natDegree_X_sub_C (t : ℚ)
    simp_rw [this]
    simp
  have hlc : (∏ t ∈ range k, (Polynomial.X - Polynomial.C (t : ℚ))).coeff k = 1 := by
    have := hmonic.coeff_natDegree
    rwa [hdeg] at this
  rw [hlc, mul_one]

lemma binomPoly_eval_nat (k n : ℕ) : (binomPoly k).eval (n : ℚ) = (n.choose k : ℚ) := by
  unfold binomPoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  by_cases hkn : k ≤ n
  · have hprod : ∏ t ∈ range k, ((n : ℚ) - (t : ℚ)) = (Nat.descFactorial n k : ℚ) := by
      rw [Nat.descFactorial_eq_prod_range]
      push_cast
      refine prod_congr rfl fun t ht => ?_
      rw [Nat.cast_sub (by have := mem_range.mp ht; omega)]
    rw [hprod, Nat.choose_eq_descFactorial_div_factorial]
    have hne : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    rw [Nat.cast_div (Nat.factorial_dvd_descFactorial n k) hne, div_eq_inv_mul]
  · push Not at hkn
    rw [Nat.choose_eq_zero_of_lt hkn, Nat.cast_zero]
    rw [prod_eq_zero (mem_range.mpr hkn) (by ring), mul_zero]

/-- Vandermonde identity in polynomial form: `C(i + Y, k) = ∑_{a=0}^k C(i, k - a) C(Y, a)`. -/
lemma binomPoly_shift (i : ℕ) (k : ℕ) :
    (binomPoly k).comp (Polynomial.C (i : ℚ) + Polynomial.X) =
      ∑ a ∈ range (k + 1), Polynomial.C ((i.choose (k - a) : ℚ)) * binomPoly a := by
  refine Polynomial.funext fun x => ?_
  -- Prove by checking equality at all natural numbers `n : ℕ`
  have hnat : ∀ n : ℕ,
      ((binomPoly k).comp (Polynomial.C (i : ℚ) + Polynomial.X)).eval (n : ℚ) =
      (∑ a ∈ range (k + 1), Polynomial.C ((i.choose (k - a) : ℚ)) * binomPoly a).eval (n : ℚ) := by
    intro n
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
        ← Nat.cast_add, binomPoly_eval_nat,
        show (∑ a ∈ range (k + 1), Polynomial.C ((i.choose (k - a) : ℚ)) * binomPoly a).eval (n : ℚ) =
          ∑ a ∈ range (k + 1), (Polynomial.C ((i.choose (k - a) : ℚ)) * binomPoly a).eval (n : ℚ) from
          map_sum (Polynomial.evalRingHom (n : ℚ)) _ _]
    simp_rw [Polynomial.eval_mul, Polynomial.eval_C, binomPoly_eval_nat]
    rw [Nat.add_choose_eq]
    push_cast
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun u v => (i.choose u : ℚ) * (n.choose v : ℚ))]
    have hsum_eq : ∑ j ∈ range k.succ, (i.choose j : ℚ) * (n.choose (k - j) : ℚ) =
        ∑ a ∈ range (k + 1), (i.choose (k - a) : ℚ) * (n.choose a : ℚ) := by
      have href := (Finset.sum_range_reflect (fun a => (i.choose (k - a) : ℚ) * (n.choose a : ℚ)) (k + 1)).symm
      rw [href]
      refine sum_congr rfl fun a ha => ?_
      have := mem_range.mp ha
      simp only [Nat.add_sub_cancel]
      rw [show k - (k - a) = a by omega]
    exact hsum_eq
  -- Two polynomials over ℚ agreeing on all ℕ are equal
  have hpoly :
      (binomPoly k).comp (Polynomial.C (i : ℚ) + Polynomial.X) =
      ∑ a ∈ range (k + 1), Polynomial.C ((i.choose (k - a) : ℚ)) * binomPoly a := by
    apply Polynomial.eq_of_infinite_eval_eq
    exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℚ))
      Nat.cast_injective hnat
  exact congrArg (fun p => p.eval x) hpoly

/-- Divided difference quotient `C(Y, a) / Y = (1/a) C(Y - 1, a - 1)` for `a ≥ 1`. -/
lemma binomPoly_div_X (a : ℕ) (ha : 1 ≤ a) :
    binomPoly a =
      Polynomial.C ((a : ℚ)⁻¹) * Polynomial.X *
        (binomPoly (a - 1)).comp (Polynomial.X - 1) := by
  unfold binomPoly
  have hfac : (a.factorial : ℚ) = (a : ℚ) * ((a - 1).factorial : ℚ) := by
    exact_mod_cast (by
      cases a with
      | zero => omega
      | succ m => simp [Nat.factorial_succ])
  rw [hfac, mul_inv]
  have hprod :
      ∏ t ∈ range a, (Polynomial.X - Polynomial.C (t : ℚ)) =
      Polynomial.X * ∏ t ∈ range (a - 1), ((Polynomial.X - 1) - Polynomial.C (t : ℚ)) := by
    cases a with
    | zero => omega
    | succ m =>
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, Polynomial.C_0, sub_zero, Nat.add_sub_cancel, mul_comm]
      congr 1
      refine prod_congr rfl fun t _ => ?_
      push_cast; rw [Polynomial.C_add, Polynomial.C_1]; ring
  rw [hprod, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp]
  simp_rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  rw [Polynomial.C_mul]; ring

/-- `lcmUpto k * (C(i + Y, k) - C(i, k)) / Y` evaluates to an integer at every `Y : ℕ`. -/
lemma lcmUpto_mul_binomPoly_div_int (k i Y : ℕ) :
    ∃ z : ℤ,
      ((Polynomial.C (Nat.lcmUpto k : ℚ) *
        ((binomPoly k).comp (Polynomial.C (i : ℚ) + Polynomial.X) -
          Polynomial.C ((i.choose k : ℚ))).divByMonic Polynomial.X)).eval (Y : ℚ) = (z : ℚ) := by
  -- Express directly using the shifted sum formula
  let Q : Polynomial ℚ :=
    ∑ a ∈ Icc 1 k,
      Polynomial.C ((i.choose (k - a) : ℚ) * (a : ℚ)⁻¹) *
        (binomPoly (a - 1)).comp (Polynomial.X - 1)
  have hmul : Polynomial.X * Q =
      (binomPoly k).comp (Polynomial.C (i : ℚ) + Polynomial.X) -
        Polynomial.C ((i.choose k : ℚ)) := by
    rw [binomPoly_shift i k]
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, binomPoly_zero, mul_one, add_sub_cancel_right]
    rw [show (∑ a ∈ range k, Polynomial.C (↑(i.choose (k - (a + 1)))) * binomPoly (a + 1)) =
        ∑ a ∈ Icc 1 k, Polynomial.C (↑(i.choose (k - a))) * binomPoly a by
      refine Finset.sum_bij (fun a _ => a + 1) ?_ ?_ ?_ ?_
      · intro a ha; exact mem_Icc.mpr ⟨by omega, by have := mem_range.mp ha; omega⟩
      · intro a _ b _ hab; omega
      · intro b hb; exact ⟨b - 1, mem_range.mpr (by have := mem_Icc.mp hb; omega), by have := mem_Icc.mp hb; omega⟩
      · intro a _; rfl]
    rw [Finset.mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [binomPoly_div_X a (mem_Icc.mp ha).1]
    simp only [Polynomial.C_mul]
    ring
  have hdiv : ((binomPoly k).comp (Polynomial.C (i : ℚ) + Polynomial.X) -
      Polynomial.C ((i.choose k : ℚ))).divByMonic Polynomial.X = Q := by
    rw [← hmul]
    exact Polynomial.mul_divByMonic_cancel_left Q Polynomial.monic_X
  rw [hdiv]
  refine ⟨∑ a ∈ Icc 1 k,
      (i.choose (k - a) : ℤ) * ((Nat.lcmUpto k / a : ℕ) : ℤ) *
        (if 1 ≤ Y then ((Y - 1).choose (a - 1) : ℤ) else (-1 : ℤ) ^ (a - 1) * ((a - 1).choose (a - 1) : ℤ)),
      ?_⟩
  -- For Y = 0 we want the exact value `(-1)^(a-1)`, which equals `(binomPoly (a-1)).eval (-1)`.
  rw [Polynomial.eval_mul, Polynomial.eval_C,
    show Q.eval (Y : ℚ) = ∑ a ∈ Icc 1 k, (Polynomial.C ((i.choose (k - a) : ℚ) * (a : ℚ)⁻¹) *
      (binomPoly (a - 1)).comp (Polynomial.X - 1)).eval (Y : ℚ) from
      map_sum (Polynomial.evalRingHom (Y : ℚ)) _ _,
    Finset.mul_sum]
  push_cast
  refine sum_congr rfl fun a ha => ?_
  have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
  have hak : a ≤ k := (mem_Icc.mp ha).2
  have hadvd : a ∣ Nat.lcmUpto k := Finset.dvd_lcm (mem_Icc.mpr ⟨ha1, hak⟩)
  have hq : (Nat.lcmUpto k : ℚ) * (a : ℚ)⁻¹ = ((Nat.lcmUpto k / a : ℕ) : ℚ) := by
    have hane : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    rw [Nat.cast_div hadvd hane, div_eq_mul_inv]
  have hcast_div : (((Nat.lcmUpto k / a : ℕ) : ℤ) : ℚ) = ((Nat.lcmUpto k / a : ℕ) : ℚ) := by
    norm_cast
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  by_cases hY : 1 ≤ Y
  · rw [if_pos hY]
    have hsub : (Y : ℚ) - 1 = ((Y - 1 : ℕ) : ℚ) := by rw [Nat.cast_sub hY, Nat.cast_one]
    rw [hsub, binomPoly_eval_nat]
    calc (Nat.lcmUpto k : ℚ) * ((i.choose (k - a) : ℚ) * (a : ℚ)⁻¹ * ((Y - 1).choose (a - 1) : ℚ))
        = (i.choose (k - a) : ℚ) * ((Nat.lcmUpto k : ℚ) * (a : ℚ)⁻¹) * ((Y - 1).choose (a - 1) : ℚ) := by ring
      _ = (i.choose (k - a) : ℚ) * ((Nat.lcmUpto k / a : ℕ) : ℚ) * ((Y - 1).choose (a - 1) : ℚ) := by rw [hq]
      _ = _ := by
          have hane : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
          rw [Nat.cast_div hadvd hane, Int.cast_div (Int.natCast_dvd_natCast.mpr hadvd) hane]
          push_cast; rfl
  · have hY0 : Y = 0 := by omega
    subst hY0
    rw [if_neg (by omega)]
    have hev : (binomPoly (a - 1)).eval ((0 : ℕ) - 1 : ℚ) = (-1 : ℚ) ^ (a - 1) := by
      unfold binomPoly
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hpr : ∏ t ∈ range (a - 1), (Polynomial.X - Polynomial.C (t : ℚ)).eval (-1 : ℚ) =
          (-1 : ℚ) ^ (a - 1) * ((a - 1).factorial : ℚ) := by
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        calc ∏ t ∈ range (a - 1), ((-1 : ℚ) - (t : ℚ))
            = ∏ t ∈ range (a - 1), ((-1 : ℚ) * ((t + 1 : ℕ) : ℚ)) :=
                prod_congr rfl fun t _ => by push_cast; ring
          _ = (-1 : ℚ) ^ (a - 1) * ∏ t ∈ range (a - 1), ((t + 1 : ℕ) : ℚ) := by
                rw [prod_mul_distrib, prod_const, card_range]
          _ = (-1 : ℚ) ^ (a - 1) * ((a - 1).factorial : ℚ) := by
                congr 1; exact_mod_cast (Nat.factorial_eq_prod_range_add_one (a - 1)).symm
      simp only [Nat.cast_zero, zero_sub, hpr]
      have hne : ((a - 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (a - 1)
      field_simp [hne]
    rw [hev]
    simp only [Nat.choose_self, Nat.cast_one, mul_one]
    calc (Nat.lcmUpto k : ℚ) * ((i.choose (k - a) : ℚ) * (a : ℚ)⁻¹ * (-1 : ℚ) ^ (a - 1))
        = (i.choose (k - a) : ℚ) * ((Nat.lcmUpto k : ℚ) * (a : ℚ)⁻¹) * (-1 : ℚ) ^ (a - 1) := by ring
      _ = (i.choose (k - a) : ℚ) * ((Nat.lcmUpto k / a : ℕ) : ℚ) * (-1 : ℚ) ^ (a - 1) := by rw [hq]
      _ = _ := by
          have hane : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
          rw [Nat.cast_div hadvd hane, Int.cast_div (Int.natCast_dvd_natCast.mpr hadvd) hane]
          push_cast; rfl

/-- Exact derivative of `binomPoly k` at a natural number `i`, multiplied by `lcmUpto k`, is an integer. -/
lemma lcmUpto_mul_binomPoly_deriv_int (k i : ℕ) :
    ∃ z : ℤ, (Nat.lcmUpto k : ℚ) * (binomPoly k).derivative.eval (i : ℚ) = (z : ℚ) := by
  -- Use Y = 0 of the divided-difference polynomial!
  let Q : Polynomial ℚ :=
    ((binomPoly k).comp (Polynomial.C (i : ℚ) + Polynomial.X) -
      Polynomial.C ((i.choose k : ℚ))).divByMonic Polynomial.X
  have hQeq : Q.eval 0 = (binomPoly k).derivative.eval (i : ℚ) := by
    let P := (binomPoly k).comp (Polynomial.C (i : ℚ) + Polynomial.X) -
      Polynomial.C ((i.choose k : ℚ))
    have hP0 : P.eval 0 = 0 := by
      simp [P, binomPoly_eval_nat]
    have hmul : Polynomial.X * Q = P := by
      have h := Polynomial.modByMonic_add_div P Polynomial.X
      have hmod : P %ₘ Polynomial.X = 0 := by
        rw [Polynomial.modByMonic_X, hP0, Polynomial.C_0]
      rw [hmod, zero_add] at h
      exact h
    have hd := congrArg (fun p : Polynomial ℚ => p.derivative.eval 0) hmul
    simp only [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, zero_mul, add_zero] at hd
    rw [hd]
    simp [P, Polynomial.derivative_comp, Polynomial.derivative_add,
      Polynomial.derivative_X]
  rcases lcmUpto_mul_binomPoly_div_int k i 0 with ⟨z, hz⟩
  rw [Polynomial.eval_mul, Polynomial.eval_C] at hz
  rw [← hQeq]
  exact ⟨z, hz⟩

/-- Exact divided difference of `binomPoly k` at distinct `i, j : ℕ`, multiplied by `lcmUpto k`, is an integer. -/
lemma lcmUpto_mul_binomPoly_divided_int (k i j : ℕ) (hij : i < j) :
    ∃ z : ℤ,
      (Nat.lcmUpto k : ℚ) * (((j.choose k : ℚ) - (i.choose k : ℚ)) / ((j : ℚ) - (i : ℚ))) = (z : ℚ) := by
  let Y := j - i
  have hY : 1 ≤ Y := by omega
  have hYcast : (Y : ℚ) = (j : ℚ) - (i : ℚ) := by rw [Nat.cast_sub (by omega)]
  have hYne : (Y : ℚ) ≠ 0 := by exact_mod_cast (by omega : Y ≠ 0)
  let P := (binomPoly k).comp (Polynomial.C (i : ℚ) + Polynomial.X) -
    Polynomial.C ((i.choose k : ℚ))
  let Q := P.divByMonic Polynomial.X
  have hP0 : P.eval 0 = 0 := by simp [P, binomPoly_eval_nat]
  have hmul : Polynomial.X * Q = P := by
    have h := Polynomial.modByMonic_add_div P Polynomial.X
    have hmod : P %ₘ Polynomial.X = 0 := by rw [Polynomial.modByMonic_X, hP0, Polynomial.C_0]
    rw [hmod, zero_add] at h
    exact h
  have hev := congrArg (fun p : Polynomial ℚ => p.eval (Y : ℚ)) hmul
  simp only [Polynomial.eval_mul, Polynomial.eval_X] at hev
  have hPY : P.eval (Y : ℚ) = (j.choose k : ℚ) - (i.choose k : ℚ) := by
    simp only [P, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [show (i : ℚ) + (Y : ℚ) = (j : ℚ) by rw [hYcast]; ring, binomPoly_eval_nat]
  have hQev : Q.eval (Y : ℚ) = ((j.choose k : ℚ) - (i.choose k : ℚ)) / ((j : ℚ) - (i : ℚ)) := by
    rw [← hYcast, eq_div_iff hYne, mul_comm, hev, hPY]
  rcases lcmUpto_mul_binomPoly_div_int k i Y with ⟨z, hz⟩
  rw [Polynomial.eval_mul, Polynomial.eval_C] at hz
  rw [← hQev]
  exact ⟨z, hz⟩

/-- Integrality of `lcmUpto k * λ(binomPoly k)`. -/
theorem lamPoly_binom_int {N : ℕ} (M : MatrixData N) (k : ℕ) :
    ∃ z : ℤ, (Nat.lcmUpto k : ℚ) * lamPoly M (binomPoly k) = (z : ℚ) := by
  unfold lamPoly
  rw [Finset.mul_sum]
  have hsum_e :
      (Nat.lcmUpto k : ℚ) * ∑ i : Fin N, poleCoeff M i * (binomPoly k).eval (idx i : ℚ) =
      ∑ i : Fin N, ∑ j ∈ univ.filter (fun j : Fin N => i < j),
        -((M.c i j + M.c j i : ℤ) : ℚ) *
          ((Nat.lcmUpto k : ℚ) *
            (((idx j).choose k : ℚ) - ((idx i).choose k : ℚ)) / ((idx j : ℚ) - (idx i : ℚ))) := by
    rw [Finset.mul_sum]
    have h1 :
        ∑ i : Fin N, poleCoeff M i * (binomPoly k).eval (idx i : ℚ) =
        ∑ i : Fin N, ∑ j ∈ univ.erase i,
          ((M.c i j + M.c j i : ℤ) : ℚ) * ((idx i).choose k : ℚ) / ((idx j : ℚ) - (idx i : ℚ)) := by
      refine sum_congr rfl fun i _ => ?_
      unfold poleCoeff
      rw [binomPoly_eval_nat, Finset.sum_mul]
      refine sum_congr rfl fun j _ => by ring
    have h2 :
        ∑ i : Fin N, poleCoeff M i * (binomPoly k).eval (idx i : ℚ) =
        ∑ i : Fin N, ∑ j ∈ univ.filter (fun j : Fin N => i < j),
          -((M.c i j + M.c j i : ℤ) : ℚ) *
            (((idx j).choose k : ℚ) - ((idx i).choose k : ℚ)) / ((idx j : ℚ) - (idx i : ℚ)) := by
      rw [h1]
      trans ∑ i : Fin N, ∑ j : Fin N,
          if i < j then
            ((M.c i j + M.c j i : ℤ) : ℚ) * ((idx i).choose k : ℚ) / ((idx j : ℚ) - (idx i : ℚ)) +
            ((M.c j i + M.c i j : ℤ) : ℚ) * ((idx j).choose k : ℚ) / ((idx i : ℚ) - (idx j : ℚ))
          else 0
      · -- Pair `(i, j)` with `(j, i)`
        trans ∑ i : Fin N, ∑ j : Fin N,
            if i = j then (0 : ℚ) else
              ((M.c i j + M.c j i : ℤ) : ℚ) * ((idx i).choose k : ℚ) / ((idx j : ℚ) - (idx i : ℚ))
        · refine sum_congr rfl fun i _ => ?_
          rw [← sum_erase_add _ _ (mem_univ i)]
          simp only [ite_true, add_zero]
          exact sum_congr rfl fun j hj => by rw [if_neg (ne_of_mem_erase hj).symm]
        have hsplit : ∀ f : Fin N → Fin N → ℚ,
            (∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else f i j) =
            (∑ i : Fin N, ∑ j : Fin N, if i < j then f i j + f j i else 0) := by
          intro f
          trans (∑ i : Fin N, ∑ j : Fin N, if i < j then f i j else 0) +
                (∑ i : Fin N, ∑ j : Fin N, if j < i then f i j else 0)
          · rw [← sum_add_distrib]
            refine sum_congr rfl fun i _ => ?_
            rw [← sum_add_distrib]
            refine sum_congr rfl fun j _ => ?_
            rcases lt_trichotomy i j with hlt | heq | hgt
            · simp [hlt, ne_of_lt hlt, not_lt.mpr hlt.le]
            · simp [heq]
            · simp [hgt, ne_of_gt hgt, not_lt.mpr hgt.le]
          · rw [sum_comm (s := univ) (t := univ) (f := fun i j => if j < i then f i j else 0)]
            rw [← sum_add_distrib]
            refine sum_congr rfl fun i _ => ?_
            rw [← sum_add_distrib]
            refine sum_congr rfl fun j _ => ?_
            by_cases h : i < j <;> simp [h]
        exact hsplit _
      · refine sum_congr rfl fun i _ => ?_
        rw [Finset.sum_filter]
        refine sum_congr rfl fun j _ => ?_
        by_cases h : i < j
        · rw [if_pos h, if_pos h]
          have hne : ((idx j : ℚ) - (idx i : ℚ)) ≠ 0 := by
            exact_mod_cast idx_sub_ne (ne_of_lt h)
          have hne' : ((idx i : ℚ) - (idx j : ℚ)) ≠ 0 := by
            exact_mod_cast idx_sub_ne (ne_of_lt h).symm
          field_simp [hne, hne']
          ring
        · simp [h]
    rw [← Finset.mul_sum, h2, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => by ring
  have hsum_e_int : ∃ ze : ℤ,
      (Nat.lcmUpto k : ℚ) * ∑ i : Fin N, poleCoeff M i * (binomPoly k).eval (idx i : ℚ) = (ze : ℚ) := by
    rw [hsum_e]
    have hterm : ∀ i j : Fin N, i < j →
        ∃ z : ℤ, -((M.c i j + M.c j i : ℤ) : ℚ) *
          ((Nat.lcmUpto k : ℚ) *
            (((idx j).choose k : ℚ) - ((idx i).choose k : ℚ)) / ((idx j : ℚ) - (idx i : ℚ))) = (z : ℚ) := by
      intro i j hij
      rcases lcmUpto_mul_binomPoly_divided_int k (idx i) (idx j) (Nat.succ_lt_succ hij) with ⟨z, hz⟩
      refine ⟨-(M.c i j + M.c j i) * z, ?_⟩
      rw [Int.cast_mul, ← hz, mul_div_assoc]
      simp only [Int.cast_neg, Int.cast_add]
    choose zf hzf using fun i j (hij : i < j) => hterm i j hij
    refine ⟨∑ i : Fin N, ∑ j ∈ univ.filter (fun j : Fin N => i < j),
        if h : i < j then zf i j h else 0, ?_⟩
    push_cast
    refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    have hij := (mem_filter.mp hj).2
    rw [dif_pos hij, ← hzf i j hij]
    push_cast; rfl
  have hsum_d_int : ∃ zd : ℤ,
      (Nat.lcmUpto k : ℚ) * ∑ i : Fin N, (diag M i : ℚ) * (binomPoly k).derivative.eval (idx i : ℚ) = (zd : ℚ) := by
    choose zd hzd using fun i : Fin N => lcmUpto_mul_binomPoly_deriv_int k (idx i)
    refine ⟨∑ i : Fin N, diag M i * zd i, ?_⟩
    rw [Finset.mul_sum]; push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [← hzd i]; ring
  rcases hsum_e_int with ⟨ze, hze⟩
  rcases hsum_d_int with ⟨zd, hzd⟩
  refine ⟨ze - zd, ?_⟩
  rw [show (∑ i : Fin N, (Nat.lcmUpto k : ℚ) * (poleCoeff M i * (binomPoly k).eval (idx i : ℚ) -
      (diag M i : ℚ) * (binomPoly k).derivative.eval (idx i : ℚ))) =
      (Nat.lcmUpto k : ℚ) * (∑ i : Fin N, poleCoeff M i * (binomPoly k).eval (idx i : ℚ)) -
      (Nat.lcmUpto k : ℚ) * (∑ i : Fin N, (diag M i : ℚ) * (binomPoly k).derivative.eval (idx i : ℚ)) by
    simp_rw [mul_sub, sum_sub_distrib, ← Finset.mul_sum]]
  rw [hze, hzd]; push_cast; ring

/-- Linearity of `lamPoly` on sums and scalar multiples. -/
lemma lamPoly_sum {M_N : ℕ} (M : MatrixData M_N) {α : Type*}
    (s : Finset α) (f : α → Polynomial ℚ) :
    lamPoly M (∑ a ∈ s, f a) = ∑ a ∈ s, lamPoly M (f a) := by
  unfold lamPoly
  have hev : ∀ (x : ℚ), (∑ a ∈ s, f a).eval x = ∑ a ∈ s, (f a).eval x := fun x =>
    map_sum (Polynomial.evalRingHom x) f s
  have hdev : ∀ (x : ℚ), (∑ a ∈ s, f a).derivative.eval x = ∑ a ∈ s, (f a).derivative.eval x := fun x => by
    rw [map_sum]; exact map_sum (Polynomial.evalRingHom x) _ _
  simp_rw [hev, hdev, Finset.mul_sum, ← sum_sub_distrib]
  exact Finset.sum_comm

lemma lamPoly_C_mul {N : ℕ} (M : MatrixData N) (c : ℚ) (f : Polynomial ℚ) :
    lamPoly M (Polynomial.C c * f) = c * lamPoly M f := by
  unfold lamPoly
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.derivative_C_mul]
  ring

lemma lamPoly_eq_zero_of_natDegree_lt {N : ℕ} (M : MatrixData N) {k : ℕ}
    (hk : ∀ r < k, lamPoly M (Polynomial.X ^ r) = 0)
    {f : Polynomial ℚ} (hf : f.natDegree < k) : lamPoly M f = 0 := by
  rw [f.as_sum_range' k hf]
  have hsum : lamPoly M (∑ r ∈ range k, Polynomial.monomial r (f.coeff r)) =
      ∑ r ∈ range k, f.coeff r * lamPoly M (Polynomial.X ^ r) := by
    rw [lamPoly_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, lamPoly_C_mul]
  rw [hsum]
  refine sum_eq_zero fun r hr => ?_
  rw [hk r (mem_range.mp hr), mul_zero]

/-- If `λ(X^r) = 0` for `r < k` and `λ(X^k) ≠ 0`, then `|λ(X^k)| ≥ k! / lcmUpto k`. -/
theorem abs_lamPoly_pow_ge {N : ℕ} (M : MatrixData N) {k : ℕ}
    (hmin : ∀ r < k, lamPoly M (Polynomial.X ^ r) = 0)
    (hne : lamPoly M (Polynomial.X ^ k) ≠ 0) :
    (k.factorial : ℚ) / (Nat.lcmUpto k : ℚ) ≤ |lamPoly M (Polynomial.X ^ k)| := by
  have heq : lamPoly M (binomPoly k) = lamPoly M (Polynomial.X ^ k) / (k.factorial : ℚ) := by
    have hsplit : binomPoly k = Polynomial.C ((k.factorial : ℚ)⁻¹) * Polynomial.X ^ k +
        (binomPoly k - Polynomial.C ((k.factorial : ℚ)⁻¹) * Polynomial.X ^ k) := by ring
    set rem := binomPoly k - Polynomial.C ((k.factorial : ℚ)⁻¹) * Polynomial.X ^ k
    have hrem : lamPoly M rem = 0 := by
      apply lamPoly_eq_zero_of_natDegree_lt M hmin
      have hle : rem.natDegree ≤ k :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (binomPoly_natDegree_le k) (by
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      have hc : rem.coeff k = 0 := by
        simp [rem, binomPoly_leading_term]
      by_cases h0 : rem.natDegree = k
      · have hlc0 : rem.leadingCoeff = 0 := by
          change rem.coeff rem.natDegree = 0
          rw [h0, hc]
        have hr0 : rem = 0 := Polynomial.leadingCoeff_eq_zero.mp hlc0
        rw [hr0, Polynomial.natDegree_zero] at h0
        have hk0 : k = 0 := h0.symm
        subst hk0
        exfalso
        exact hne (by simpa [pow_zero] using lamPoly_one M)
      · omega
    have hadd : lamPoly M (binomPoly k) =
        lamPoly M (Polynomial.C ((k.factorial : ℚ)⁻¹) * Polynomial.X ^ k) + lamPoly M rem := by
      conv_lhs => rw [hsplit]
      unfold lamPoly
      simp_rw [Polynomial.eval_add, Polynomial.derivative_add, Polynomial.eval_add]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [hadd, hrem, add_zero, lamPoly_C_mul, div_eq_inv_mul]
  rcases lamPoly_binom_int M k with ⟨z, hz⟩
  have hfac_pos : (0 : ℚ) < (k.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos k
  have hlcm_pos : (0 : ℚ) < (Nat.lcmUpto k : ℚ) := by exact_mod_cast Nat.lcmUpto_pos k
  have hzne : z ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hz
    have hlb : lamPoly M (binomPoly k) = 0 := by
      exact (mul_eq_zero.mp hz).resolve_left hlcm_pos.ne'
    rw [heq, div_eq_zero_iff] at hlb
    exact hlb.elim hne hfac_pos.ne'
  have hzabs : (1 : ℚ) ≤ |(z : ℚ)| := by
    exact_mod_cast Int.one_le_abs hzne
  have hmul_abs : (1 : ℚ) ≤ (Nat.lcmUpto k : ℚ) * |lamPoly M (Polynomial.X ^ k)| / (k.factorial : ℚ) := by
    calc (1 : ℚ) ≤ |(z : ℚ)| := hzabs
      _ = |(Nat.lcmUpto k : ℚ) * lamPoly M (binomPoly k)| := by rw [hz]
      _ = (Nat.lcmUpto k : ℚ) * |lamPoly M (binomPoly k)| := by
          rw [abs_mul, abs_of_pos hlcm_pos]
      _ = (Nat.lcmUpto k : ℚ) * |lamPoly M (Polynomial.X ^ k)| / (k.factorial : ℚ) := by
          rw [heq, abs_div, abs_of_pos hfac_pos]; ring
  rw [div_le_iff₀ hlcm_pos]
  rw [le_div_iff₀ hfac_pos, one_mul] at hmul_abs
  linarith

/-- Integer forward difference operator `Δ^j f(i)`. -/
def fwdDiffZ : ℕ → (ℤ → ℤ) → ℤ → ℤ
  | 0, f, i => f i
  | j + 1, f, i => fwdDiffZ j f (i + 1) - fwdDiffZ j f i

lemma fwdDiffZ_linear (j : ℕ) (f g : ℤ → ℤ) (a b : ℤ) (i : ℤ) :
    fwdDiffZ j (fun x => a * f x + b * g x) i = a * fwdDiffZ j f i + b * fwdDiffZ j g i := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => simp only [fwdDiffZ, ih]; ring

/-- Forward difference of a shifted sequence equals shifted forward difference. -/
lemma fwdDiffZ_shift (j : ℕ) (f : ℤ → ℤ) (s i : ℤ) :
    fwdDiffZ j (fun x => f (x + s)) i = fwdDiffZ j f (i + s) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    simp only [fwdDiffZ, ih]
    rw [show i + 1 + s = i + s + 1 by ring]

/-- Binomial expansion of the `j`-th forward difference. -/
lemma fwdDiffZ_eq_sum_choose (j : ℕ) (f : ℤ → ℤ) (i : ℤ) :
    fwdDiffZ j f i = ∑ l ∈ range (j + 1), (-1 : ℤ) ^ (j - l) * (j.choose l : ℤ) * f (i + l) := by
  induction j generalizing i with
  | zero => simp [fwdDiffZ]
  | succ j ih =>
    simp only [fwdDiffZ, ih]
    rw [sum_range_succ (fun l => (-1 : ℤ) ^ (j - l) * (j.choose l : ℤ) * f (i + 1 + l)) j]
    rw [sum_range_succ' (fun l => (-1 : ℤ) ^ (j - l) * (j.choose l : ℤ) * f (i + l)) j]
    rw [sum_range_succ' (fun l => (-1 : ℤ) ^ (j + 1 - l) * ((j + 1).choose l : ℤ) * f (i + l)) (j + 1)]
    rw [sum_range_succ (fun l => (-1 : ℤ) ^ (j + 1 - (l + 1)) * ((j + 1).choose (l + 1) : ℤ) * f (i + (l + 1 : ℕ))) j]
    have h1 :
        ∑ l ∈ range j, (-1 : ℤ) ^ (j - l) * (j.choose l : ℤ) * f (i + 1 + l) -
        ∑ l ∈ range j, (-1 : ℤ) ^ (j - (l + 1)) * (j.choose (l + 1) : ℤ) * f (i + (l + 1 : ℕ)) =
        ∑ l ∈ range j, (-1 : ℤ) ^ (j + 1 - (l + 1)) * ((j + 1).choose (l + 1) : ℤ) * f (i + (l + 1 : ℕ)) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun l hl => ?_
      have hlj : l < j := mem_range.mp hl
      have heq_arg : i + 1 + (l : ℤ) = i + ((l + 1 : ℕ) : ℤ) := by push_cast; ring
      have hs1 : j - l = j - (l + 1) + 1 := by omega
      have hs2 : j + 1 - (l + 1) = j - l := by omega
      rw [heq_arg, hs2, Nat.choose_succ_succ, Nat.cast_add, hs1, pow_succ]
      push_cast; ring
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.choose_zero_right, Nat.sub_zero, add_zero, Int.cast_id]
    have harg0 : i + 1 + (j : ℤ) = i + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [harg0, pow_succ]
    linarith [h1]

/-- Forward difference commutes with `fwdDiffZ 1`. -/
lemma fwdDiffZ_fwdDiffZ_one (j : ℕ) (f : ℤ → ℤ) (i : ℤ) :
    fwdDiffZ j (fwdDiffZ 1 f) i = fwdDiffZ (j + 1) f i := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    simp only [fwdDiffZ]
    have h1 : ∀ x : ℤ, fwdDiffZ 1 f x = f (x + 1) - f x := fun x => rfl
    have hlin := fwdDiffZ_linear j (fun x => f (x + 1)) f 1 (-1)
    have hfn : (fun x => 1 * f (x + 1) + -1 * f x) = (fun x => f (x + 1) - f x) := funext fun x => by ring
    change fwdDiffZ j (fun x => f (x + 1) - f x) (i + 1) - fwdDiffZ j (fun x => f (x + 1) - f x) i =
      fwdDiffZ j f (i + 1 + 1) - fwdDiffZ j f (i + 1) - (fwdDiffZ j f (i + 1) - fwdDiffZ j f i)
    rw [← hfn, hlin (i + 1), hlin i, fwdDiffZ_shift j f 1 (i + 1), fwdDiffZ_shift j f 1 i]
    ring

/-- Forward difference addition: `Δ^a (Δ^b f) = Δ^(a+b) f`. -/
lemma fwdDiffZ_add (a b : ℕ) (f : ℤ → ℤ) (i : ℤ) :
    fwdDiffZ a (fwdDiffZ b f) i = fwdDiffZ (a + b) f i := by
  induction b generalizing f i with
  | zero => rfl
  | succ b ih =>
    have : fwdDiffZ (b + 1) f = fwdDiffZ b (fwdDiffZ 1 f) := by
      funext x; exact (fwdDiffZ_fwdDiffZ_one b f x).symm
    rw [this, ih, show a + (b + 1) = (a + b) + 1 by omega, ← fwdDiffZ_fwdDiffZ_one]

/-- Forward difference of the identity function vanishes for order ≥ 2. -/
lemma fwdDiffZ_id_zero (j : ℕ) (hj : 2 ≤ j) : fwdDiffZ j (fun x : ℤ => x) 0 = 0 := by
  have h2 : ∀ x : ℤ, fwdDiffZ 2 (fun t : ℤ => t) x = 0 := fun x => by
    simp only [fwdDiffZ]; ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm 2 m, ← fwdDiffZ_add]
  have h0 : fwdDiffZ 2 (fun t : ℤ => t) = fun _ => 0 := funext h2
  rw [h0]
  have hz : ∀ (n : ℕ) (x : ℤ), fwdDiffZ n (fun _ : ℤ => (0 : ℤ)) x = 0 := fun n => by
    induction n with
    | zero => intro _; rfl
    | succ n ihn => intro x; simp [fwdDiffZ, ihn]
  exact hz m 0

/-- Newton interpolation identity: `f n = ∑_{j=0}^n (Δ^j f 0) C(n, j)` for `n : ℕ`. -/
lemma newton_eval_nat (f : ℤ → ℤ) (n : ℕ) :
    f (n : ℤ) = ∑ j ∈ range (n + 1), fwdDiffZ j f 0 * (n.choose j : ℤ) := by
  induction n generalizing f with
  | zero => simp [fwdDiffZ]
  | succ n ih =>
    have hshift : f ((n + 1 : ℕ) : ℤ) = f (n : ℤ) + fwdDiffZ 1 f (n : ℤ) := by
      simp [fwdDiffZ]
    rw [hshift, ih f, ih (fwdDiffZ 1 f)]
    simp_rw [fwdDiffZ_fwdDiffZ_one]
    rw [sum_range_succ' (fun j => fwdDiffZ j f 0 * ((n + 1).choose j : ℤ)) (n + 1)]
    rw [sum_range_succ' (fun j => fwdDiffZ j f 0 * (n.choose j : ℤ)) n]
    rw [sum_range_succ (fun j => fwdDiffZ (j + 1) f 0 * (n.choose j : ℤ)) n]
    rw [sum_range_succ (fun j => fwdDiffZ (j + 1) f 0 * ((n + 1).choose (j + 1) : ℤ)) n]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.choose_self]
    have hcomb :
        ∑ k ∈ range n, fwdDiffZ (k + 1) f 0 * (n.choose (k + 1) : ℤ) +
        ∑ k ∈ range n, fwdDiffZ (k + 1) f 0 * (n.choose k : ℤ) =
        ∑ k ∈ range n, fwdDiffZ (k + 1) f 0 * ((n + 1).choose (k + 1) : ℤ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    linarith [hcomb]

/-- Recurrence for `p`-periodic integer sequences: `∑_{l=1}^p C(p, l) Δ^l f(i) = 0`. -/
lemma fwdDiffZ_periodic_rec {p : ℕ} (hp : p.Prime) {f : ℤ → ℤ}
    (hper : ∀ i : ℤ, f (i + p) = f i) (i : ℤ) :
    ∑ l ∈ Icc 1 p, (p.choose l : ℤ) * fwdDiffZ l f i = 0 := by
  have hexp : ∀ n : ℕ, f (i + n) = ∑ l ∈ range (n + 1), (n.choose l : ℤ) * fwdDiffZ l f i := by
    intro n
    have h := newton_eval_nat (fun x => f (i + x)) n
    have hsh : ∀ l, fwdDiffZ l (fun x => f (i + x)) 0 = fwdDiffZ l f i := by
      intro l
      have hcomm : (fun x => f (i + x)) = (fun x => f (x + i)) := funext fun x => by ring_nf
      rw [hcomm, fwdDiffZ_shift, zero_add]
    simp_rw [hsh] at h
    rw [h]
    exact sum_congr rfl fun l _ => mul_comm _ _
  have h := hexp p
  rw [hper i, sum_range_succ'] at h
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul] at h
  change f i = ∑ k ∈ range p, (p.choose (k + 1) : ℤ) * fwdDiffZ (k + 1) f i + f i at h
  have hsplit :
      ∑ l ∈ range p, (p.choose (l + 1) : ℤ) * fwdDiffZ (l + 1) f i =
      ∑ l ∈ Icc 1 p, (p.choose l : ℤ) * fwdDiffZ l f i := by
    refine Finset.sum_bij (fun l _ => l + 1) ?_ ?_ ?_ ?_
    · intro l hl; exact mem_Icc.mpr ⟨by omega, by have := mem_range.mp hl; omega⟩
    · intro a _ b _ hab; omega
    · intro b hb; exact ⟨b - 1, mem_range.mpr (by have := mem_Icc.mp hb; omega), by have := mem_Icc.mp hb; omega⟩
    · intro _ _; rfl
  linarith [h, hsplit]

/-- Key valuation lower bound: if `f` is `p`-periodic (`p` prime) and `f i ≡ i [ZMOD p]`,
then `p ^ ⌈(j - 1) / (p - 1)⌉ ∣ Δ^j f(0)` for all `j ≥ 1`. -/
theorem fwdDiffZ_periodic_dvd {p : ℕ} (hp : p.Prime) {f : ℤ → ℤ}
    (hper : ∀ i : ℤ, f (i + p) = f i)
    (hmod : ∀ i : ℤ, (p : ℤ) ∣ f i - i) :
    ∀ j : ℕ, 1 ≤ j → (p : ℤ) ^ ((j - 1 + (p - 2)) / (p - 1)) ∣ fwdDiffZ j f 0 := by
  have hp2 : 2 ≤ p := hp.two_le
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj1
    by_cases hjp : j < p
    · by_cases hj2 : j = 1
      · subst hj2
        simp only [Nat.sub_self, zero_add]
        have : (p - 2) / (p - 1) = 0 := Nat.div_eq_of_lt (by omega)
        simp [this]
      · have hjge2 : 2 ≤ j := by omega
        have hexp : (j - 1 + (p - 2)) / (p - 1) = 1 := by
          have h1 : p - 1 ≤ j - 1 + (p - 2) := by omega
          have h2 : j - 1 + (p - 2) < 2 * (p - 1) := by omega
          have hle1 : 1 ≤ (j - 1 + (p - 2)) / (p - 1) :=
            (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          have hlt2 : (j - 1 + (p - 2)) / (p - 1) < 2 :=
            Nat.div_lt_of_lt_mul (by omega)
          omega
        rw [hexp, pow_one]
        have hlin : fwdDiffZ j f 0 = fwdDiffZ j (fun x => f x - x) 0 + fwdDiffZ j (fun x => x) 0 := by
          have := fwdDiffZ_linear j f (fun x => x) 1 (-1) 0
          have hfn : (fun x => 1 * f x + -1 * x) = (fun x => f x - x) := funext fun x => by ring
          rw [hfn] at this
          linarith
        rw [hlin, fwdDiffZ_id_zero j hjge2, add_zero]
        have hdvd_all : ∀ k i : ℤ, (p : ℤ) ∣ fwdDiffZ k.toNat (fun x => f x - x) i := fun k i => by
          clear hlin
          induction k.toNat generalizing i with
          | zero => exact hmod i
          | succ m ihm => exact dvd_sub (ihm (i + 1)) (ihm i)
        exact hdvd_all (j : ℤ) 0
    · push Not at hjp
      -- Apply Δ^(j - p) to the periodicity recurrence
      have hrec := fwdDiffZ_periodic_rec hp hper
      have h0 : fwdDiffZ (j - p) (fun i => ∑ l ∈ Icc 1 p, (p.choose l : ℤ) * fwdDiffZ l f i) 0 = 0 := by
        have hfn : (fun i => ∑ l ∈ Icc 1 p, (p.choose l : ℤ) * fwdDiffZ l f i) = fun _ => 0 :=
          funext hrec
        rw [hfn]
        induction (j - p) with
        | zero => rfl
        | succ m ihm =>
          simp only [fwdDiffZ]
          clear hfn hrec
          have hz : ∀ n i, fwdDiffZ n (fun _ : ℤ => (0 : ℤ)) i = 0 := fun n => by
            induction n with
            | zero => intro _; rfl
            | succ n ihn => intro i; simp [fwdDiffZ, ihn]
          simp [hz]
      have hpush : ∀ (s : Finset ℕ) (g : ℕ → ℤ → ℤ) (m : ℕ) (i : ℤ),
          fwdDiffZ m (fun x => ∑ l ∈ s, g l x) i = ∑ l ∈ s, fwdDiffZ m (g l) i := by
        intro s g m
        induction m with
        | zero => intro _; rfl
        | succ m ihm =>
          intro i
          simp only [fwdDiffZ, ihm, ← sum_sub_distrib]
      have hscale : ∀ (m : ℕ) (c : ℤ) (g : ℤ → ℤ) (i : ℤ),
          fwdDiffZ m (fun x => c * g x) i = c * fwdDiffZ m g i := by
        intro m c g
        induction m with
        | zero => intro _; rfl
        | succ m ihm => intro i; simp only [fwdDiffZ, ihm]; ring
      rw [hpush] at h0
      simp_rw [hscale, fwdDiffZ_add] at h0
      have hsplit : ∑ l ∈ Icc 1 p, (p.choose l : ℤ) * fwdDiffZ (j - p + l) f 0 =
          fwdDiffZ j f 0 + ∑ l ∈ Icc 1 (p - 1), (p.choose l : ℤ) * fwdDiffZ (j - p + l) f 0 := by
        rw [show Icc 1 p = insert p (Icc 1 (p - 1)) by
          ext l; simp only [mem_Icc, mem_insert]; omega]
        rw [sum_insert (by simp only [mem_Icc]; omega)]
        simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_add_cancel hjp]
      rw [hsplit] at h0
      have heq : fwdDiffZ j f 0 =
          -(∑ l ∈ Icc 1 (p - 1), (p.choose l : ℤ) * fwdDiffZ (j - p + l) f 0) := by linarith
      rw [heq]
      refine dvd_neg.mpr (Finset.dvd_sum fun l hl => ?_)
      have hl1 : 1 ≤ l := (mem_Icc.mp hl).1
      have hlp : l < p := by have := (mem_Icc.mp hl).2; omega
      have hcp : (p : ℤ) ∣ (p.choose l : ℤ) :=
        Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) hlp)
      have hind := ih (j - p + l) (by omega) (by omega)
      have hexp_le : (j - 1 + (p - 2)) / (p - 1) ≤ 1 + (j - p + l - 1 + (p - 2)) / (p - 1) := by
        have h1 : j - 1 + (p - 2) ≤ (p - 1) + (j - p + l - 1 + (p - 2)) := by omega
        calc (j - 1 + (p - 2)) / (p - 1)
            ≤ ((p - 1) + (j - p + l - 1 + (p - 2))) / (p - 1) := Nat.div_le_div_right h1
          _ = 1 + (j - p + l - 1 + (p - 2)) / (p - 1) := by
              rw [Nat.add_div_left _ (by omega)]; ring
      refine dvd_trans (pow_dvd_pow (p : ℤ) hexp_le) ?_
      rw [pow_add, pow_one]
      exact mul_dvd_mul hcp hind

/-- Helper inequality: `⌈(j - 1) / (p - 1)⌉ ≥ ⌊j / p⌋` for all `j ≥ 1`, `p ≥ 2`. -/
lemma ceil_div_ge_floor_div {p j : ℕ} (hp : 2 ≤ p) (hj : 1 ≤ j) :
    j / p ≤ (j - 1 + (p - 2)) / (p - 1) := by
  have hm : p * (j / p) ≤ j := Nat.mul_div_le j p
  by_cases hm0 : j / p = 0
  · simp [hm0]
  · have hm1 : 1 ≤ j / p := Nat.pos_of_ne_zero hm0
    have hmul : (p - 1) * (j / p) ≤ j - 1 + (p - 2) := by
      have hp1 : p * (j / p) ≤ j := hm
      have hp2 : j / p ≤ p * (j / p) := Nat.le_mul_of_pos_left _ (by omega)
      zify [hp, hj, (show 1 ≤ p by omega)]
      have hm' : (p : ℤ) * ((j / p : ℕ) : ℤ) ≤ (j : ℤ) := by exact_mod_cast hm
      nlinarith
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul)

/-- Helper inequality: for `j ≥ p ≥ 2`, `⌈(j - 1) / (p - 1)⌉ - Nat.log p j ≥ j / p - 1`. -/
lemma ceil_div_sub_log_ge {p j : ℕ} (hp : 2 ≤ p) (hj : p ≤ j) :
    j / p - 1 ≤ (j - 1 + (p - 2)) / (p - 1) - Nat.log p j := by
  set b := Nat.log p j
  have hb1 : 1 ≤ b := Nat.le_log_of_pow_le (by omega) (by simpa using hj)
  have hpb : p ^ b ≤ j := Nat.pow_log_le_self p (by omega)
  have hkey : (p - 1) * (b - 1) ≤ p ^ (b - 1) - 1 := by
    have : ∀ m : ℕ, (p - 1) * m ≤ p ^ m - 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
        have h2 : p ^ (m + 1) = p * p ^ m := by ring
        have hp' : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
        have hpm' : (1 : ℤ) ≤ (p ^ m : ℕ) := by exact_mod_cast h1
        have hih' : ((p - 1 : ℕ) : ℤ) * (m : ℤ) ≤ ((p ^ m : ℕ) : ℤ) - 1 := by exact_mod_cast ih
        have hp1' : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
        have hsub' : ((p ^ (m + 1) - 1 : ℕ) : ℤ) = (p : ℤ) * ((p ^ m : ℕ) : ℤ) - 1 := by
          have : 1 ≤ p ^ (m + 1) := by rw [h2]; exact Nat.mul_pos (by omega) h1
          rw [Nat.cast_sub this, h2]; push_cast; ring
        have hgoal : ((p : ℤ) - 1) * ((m + 1 : ℕ) : ℤ) ≤ (p : ℤ) * ((p ^ m : ℕ) : ℤ) - 1 := by
          have hih_z : ((p : ℤ) - 1) * (m : ℤ) ≤ ((p ^ m : ℕ) : ℤ) - 1 := by rwa [hp1'] at hih'
          have hstep : (p : ℤ) * (((p : ℤ) - 1) * (m : ℤ)) ≤ (p : ℤ) * (((p ^ m : ℕ) : ℤ) - 1) :=
            mul_le_mul_of_nonneg_left hih_z (by omega)
          have h1' : ((p : ℤ) - 1) * (m : ℤ) ≤ (p : ℤ) * (((p : ℤ) - 1) * (m : ℤ)) :=
            le_mul_of_one_le_left (mul_nonneg (by omega) (Nat.cast_nonneg m)) (by omega)
          have hsub_ge : (p : ℤ) - 1 ≤ (p : ℤ) * ((p ^ m : ℕ) : ℤ) - 1 - ((p : ℤ) - 1) * (m : ℤ) := by
            linarith [hstep, h1']
          rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
          linarith [hsub_ge]
        have hgoal' : (((p - 1) * (m + 1) : ℕ) : ℤ) ≤ ((p ^ (m + 1) - 1 : ℕ) : ℤ) := by
          rw [Nat.cast_mul, hp1', hsub']; exact hgoal
        exact_mod_cast hgoal'
    exact this (b - 1)
  have hmul : p * (p - 1) * (b - 1) ≤ j - p := by
    have h1 : p * (p ^ (b - 1) - 1) = p ^ b - p := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ', Nat.sub_add_cancel hb1]
    have h2 : p * (p - 1) * (b - 1) ≤ p * (p ^ (b - 1) - 1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left p hkey
    omega
  have hfin : (p - 1) * (j / p + b - 1) ≤ j - 1 + (p - 2) := by
    have hjm : p * (j / p) ≤ j := Nat.mul_div_le j p
    have hq1 : 1 ≤ j / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h1 : (p : ℤ) * ((p - 1 : ℕ) : ℤ) * ((b - 1 : ℕ) : ℤ) ≤ (j : ℤ) - (p : ℤ) := by
      rw [← Nat.cast_sub (by omega : p ≤ j)]; exact_mod_cast hmul
    have h2 : (p : ℤ) * ((j / p : ℕ) : ℤ) ≤ (j : ℤ) := by exact_mod_cast hjm
    have h3 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have h4 : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
    have hgoal : ((p : ℤ) - 1) * (((j / p : ℕ) : ℤ) + (b : ℤ) - 1) ≤ (j : ℤ) - 1 + ((p : ℤ) - 2) := by
      rw [h3, h4] at h1
      have hp' : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
      have hb' : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb1
      have hq' : (1 : ℤ) ≤ ((j / p : ℕ) : ℤ) := by exact_mod_cast hq1
      nlinarith
    have hcastL : (((p - 1) * (j / p + b - 1) : ℕ) : ℤ) = ((p : ℤ) - 1) * (((j / p : ℕ) : ℤ) + (b : ℤ) - 1) := by
      rw [Nat.cast_mul, h3, Nat.cast_sub (by omega : 1 ≤ j / p + b), Nat.cast_add, Nat.cast_one]
    have hcastR : ((j - 1 + (p - 2) : ℕ) : ℤ) = (j : ℤ) - 1 + ((p : ℤ) - 2) := by
      rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_sub hp, Nat.cast_one, Nat.cast_ofNat]
    have hgoal' : (((p - 1) * (j / p + b - 1) : ℕ) : ℤ) ≤ ((j - 1 + (p - 2) : ℕ) : ℤ) := by
      rw [hcastL, hcastR]; exact hgoal
    exact_mod_cast hgoal'
  have hdiv : j / p + b - 1 ≤ (j - 1 + (p - 2)) / (p - 1) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hfin)
  omega

/-- Newton interpolation polynomial `F(X) = ∑_{j=0}^{k-1} (Δ^j f 0) C(X, j)`. -/
noncomputable def newtonPoly (k : ℕ) (f : ℤ → ℤ) : Polynomial ℚ :=
  ∑ j ∈ range k, Polynomial.C (fwdDiffZ j f 0 : ℚ) * binomPoly j

lemma newtonPoly_natDegree_lt {k : ℕ} (hk : 1 ≤ k) (f : ℤ → ℤ) :
    (newtonPoly k f).natDegree < k := by
  unfold newtonPoly
  have hle : (∑ j ∈ range k, Polynomial.C (fwdDiffZ j f 0 : ℚ) * binomPoly j).natDegree ≤ k - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((binomPoly_natDegree_le j).trans (by have := mem_range.mp hj; omega))
  omega

/-- `f n - F(n) ∈ p^(k/p) ℤ` for every `n : ℕ`. -/
theorem newtonPoly_sub_dvd {p k : ℕ} (hp : p.Prime) {f : ℤ → ℤ}
    (hper : ∀ i : ℤ, f (i + p) = f i)
    (hmod : ∀ i : ℤ, (p : ℤ) ∣ f i - i) (n : ℕ) :
    ∃ z : ℤ, (p : ℤ) ^ (k / p) ∣ z ∧ (f (n : ℤ) : ℚ) - (newtonPoly k f).eval (n : ℚ) = (z : ℚ) := by
  rw [newton_eval_nat f n]
  unfold newtonPoly
  rw [show (∑ j ∈ range k, Polynomial.C (fwdDiffZ j f 0 : ℚ) * binomPoly j).eval (n : ℚ) =
      ∑ j ∈ range k, (Polynomial.C (fwdDiffZ j f 0 : ℚ) * binomPoly j).eval (n : ℚ) from
      map_sum (Polynomial.evalRingHom (n : ℚ)) _ _]
  simp_rw [Polynomial.eval_mul, Polynomial.eval_C, binomPoly_eval_nat]
  by_cases hnk : n < k
  · refine ⟨0, dvd_zero _, ?_⟩
    have heq : ∑ j ∈ range k, (fwdDiffZ j f 0 : ℚ) * (n.choose j : ℚ) =
        ∑ j ∈ range (n + 1), (fwdDiffZ j f 0 : ℚ) * (n.choose j : ℚ) := by
      symm
      refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
      rw [mem_range] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    rw [heq]; push_cast; ring
  · push Not at hnk
    refine ⟨∑ j ∈ Ico k (n + 1), fwdDiffZ j f 0 * (n.choose j : ℤ), ?_, ?_⟩
    · refine Finset.dvd_sum fun j hj => ?_
      have hjk : k ≤ j := (mem_Ico.mp hj).1
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hj1' : 1 ≤ j := by omega
        have hd := fwdDiffZ_periodic_dvd hp hper hmod j hj1'
        have hexp : k / p ≤ (j - 1 + (p - 2)) / (p - 1) :=
          (Nat.div_le_div_right hjk).trans (ceil_div_ge_floor_div hp.two_le hj1')
        exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow (p : ℤ) hexp) hd) _
    · push_cast
      rw [← Finset.sum_range_add_sum_Ico
        (fun j => (fwdDiffZ j f 0 : ℚ) * (n.choose j : ℚ)) (by omega : k ≤ n + 1)]
      ring

/-- Derivative of the Newton interpolation polynomial lies in `p^(k/p - 1) ℤ_(p)`. -/
theorem newtonPoly_deriv_memLocPow {p k : ℕ} (hp : p.Prime) {f : ℤ → ℤ}
    (hper : ∀ i : ℤ, f (i + p) = f i)
    (hmod : ∀ i : ℤ, (p : ℤ) ∣ f i - i)
    (hm : 1 ≤ k / p) (n : ℕ) :
    MemLocPow p (k / p - 1) ((newtonPoly k f).derivative.eval (n : ℚ)) := by
  -- Use the finite Taylor identity at `Y = p^t` for a sufficiently large `t`.
  -- Choose `t` so that `p^t` clears the denominator of the quadratic+ Taylor tail times `p^(k/p - 1)`.
  set m := k / p
  let F := newtonPoly k f
  let shiftF := F.comp (Polynomial.C (n : ℚ) + Polynomial.X) - Polynomial.C (F.eval (n : ℚ))
  let Q := shiftF.divByMonic Polynomial.X
  have hS0 : shiftF.eval 0 = 0 := by simp [shiftF]
  have hmul : Polynomial.X * Q = shiftF := by
    have h := Polynomial.modByMonic_add_div shiftF Polynomial.X
    have hmod0 : shiftF %ₘ Polynomial.X = 0 := by rw [Polynomial.modByMonic_X, hS0, Polynomial.C_0]
    rw [hmod0, zero_add] at h
    exact h
  have hQ0 : Q.eval 0 = F.derivative.eval (n : ℚ) := by
    have hd := congrArg (fun q : Polynomial ℚ => q.derivative.eval 0) hmul
    simp only [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, zero_mul, add_zero] at hd
    rw [hd]
    simp [shiftF, Polynomial.derivative_comp, Polynomial.derivative_add,
      Polynomial.derivative_C, Polynomial.derivative_X]
  -- Pick a single natural denominator `D` clearing all coefficients of `Q`
  let D : ℕ := ∏ r ∈ range (Q.natDegree + 1), (Q.coeff r).den
  have hDpos : 0 < D := Finset.prod_pos fun r _ => (Q.coeff r).pos
  have hDint : ∀ r : ℕ, ∃ z : ℤ, (D : ℚ) * Q.coeff r = (z : ℚ) := by
    intro r
    by_cases hr : r ≤ Q.natDegree
    · have hdvd : (Q.coeff r).den ∣ D := Finset.dvd_prod_of_mem _ (mem_range.mpr (by omega))
      rcases hdvd with ⟨u, hu⟩
      refine ⟨(Q.coeff r).num * (u : ℤ), ?_⟩
      rw [hu]; push_cast
      have hne : ((Q.coeff r).den : ℚ) ≠ 0 := by exact_mod_cast (Q.coeff r).pos.ne'
      calc ((Q.coeff r).den : ℚ) * u * Q.coeff r
          = u * (Q.coeff r * (Q.coeff r).den) := by ring
        _ = u * (Q.coeff r).num := by rw [Rat.mul_den_eq_num]
        _ = (Q.coeff r).num * u := by ring
    · exact ⟨0, by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp⟩
  let t : ℕ := m + D.factorization p
  have ht1 : 1 ≤ t := by omega
  set Y : ℕ := p ^ t
  have hYpos : 0 < Y := Nat.pow_pos hp.pos
  have hYne : (Y : ℚ) ≠ 0 := by exact_mod_cast hYpos.ne'
  -- Step 1: `Q(Y) - Q(0) ∈ p^(m - 1) ℤ_(p)`
  have htail : MemLocPow p (m - 1) (Q.eval (Y : ℚ) - Q.eval 0) := by
    have heq' : Q.eval (Y : ℚ) - Q.eval 0 =
        ∑ r ∈ range Q.natDegree, Q.coeff (r + 1) * (Y : ℚ) ^ (r + 1) := by
      rw [Polynomial.eval_eq_sum_range, sum_range_succ', ← Polynomial.coeff_zero_eq_eval_zero]
      simp [add_sub_cancel_right]
    rw [heq']
    refine MemLocPow.sum hp _ _ fun r _ => ?_
    rcases hDint (r + 1) with ⟨z, hz⟩
    apply MemLocPow.memLocPow_of_int_mul_nat hp hDpos.ne'
    refine ⟨z * (p : ℤ) ^ (t * (r + 1)), ?_, ?_⟩
    · calc Q.coeff (r + 1) * (Y : ℚ) ^ (r + 1) * (D : ℚ)
          = ((D : ℚ) * Q.coeff (r + 1)) * (Y : ℚ) ^ (r + 1) := by ring
        _ = (z : ℚ) * ((p : ℚ) ^ t) ^ (r + 1) := by rw [hz]; push_cast [Y]; rfl
        _ = _ := by rw [← pow_mul]; push_cast; ring
    · have hexp : m - 1 + D.factorization p ≤ t * (r + 1) := by
        have : t ≤ t * (r + 1) := Nat.le_mul_of_pos_right t (Nat.succ_pos r)
        omega
      exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hexp) z
  -- Step 2: `Q(Y) = (F(n + Y) - F(n)) / Y = -∑_{j=k}^{n+Y} Δ^j f(0) * (C(n+Y, j) - C(n, j)) / Y ∈ p^(m - 1) ℤ_(p)`
  have hQY : MemLocPow p (m - 1) (Q.eval (Y : ℚ)) := by
    have hev := congrArg (fun q : Polynomial ℚ => q.eval (Y : ℚ)) hmul
    simp only [Polynomial.eval_mul, Polynomial.eval_X, shiftF,
      Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_C] at hev
    have hQeval : Q.eval (Y : ℚ) = (F.eval ((n + Y : ℕ) : ℚ) - F.eval (n : ℚ)) / (Y : ℚ) := by
      rw [eq_div_iff hYne, mul_comm, hev]
      push_cast; rfl
    have hperY : f ((n + Y : ℕ) : ℤ) = f (n : ℤ) := by
      have : ∀ s : ℕ, f ((n : ℤ) + (s : ℤ) * (p : ℤ)) = f (n : ℤ) := fun s => by
        induction s with
        | zero => simp
        | succ s ihs =>
          rw [show (n : ℤ) + ((s + 1 : ℕ) : ℤ) * (p : ℤ) = ((n : ℤ) + (s : ℤ) * (p : ℤ)) + p by
            push_cast; ring, hper, ihs]
      have hYp : (Y : ℤ) = ((p ^ (t - 1) : ℕ) : ℤ) * (p : ℤ) := by
        have : p ^ t = p ^ (t - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel ht1]
        exact_mod_cast this
      push_cast; rw [hYp]; exact this (p ^ (t - 1))
    let M := max k (n + Y + 1)
    have hdiff : F.eval ((n + Y : ℕ) : ℚ) - F.eval (n : ℚ) =
        -∑ j ∈ Ico k M, (fwdDiffZ j f 0 : ℚ) *
          (((n + Y).choose j : ℚ) - (n.choose j : ℚ)) := by
      have hk_le : k ≤ M := le_max_left _ _
      have hny_le : n + Y + 1 ≤ M := le_max_right _ _
      have hf1 : (f ((n + Y : ℕ) : ℤ) : ℚ) - F.eval ((n + Y : ℕ) : ℚ) =
          ∑ j ∈ Ico k M, (fwdDiffZ j f 0 : ℚ) * ((n + Y).choose j : ℚ) := by
        rw [newton_eval_nat f (n + Y)]
        unfold F newtonPoly
        rw [show (∑ j ∈ range k, Polynomial.C (fwdDiffZ j f 0 : ℚ) * binomPoly j).eval ((n + Y : ℕ) : ℚ) =
            ∑ j ∈ range k, (Polynomial.C (fwdDiffZ j f 0 : ℚ) * binomPoly j).eval ((n + Y : ℕ) : ℚ) from
            map_sum (Polynomial.evalRingHom ((n + Y : ℕ) : ℚ)) _ _]
        simp_rw [Polynomial.eval_mul, Polynomial.eval_C, binomPoly_eval_nat]
        push_cast
        have hpad1 : ∑ j ∈ range (n + Y + 1), (fwdDiffZ j f 0 : ℚ) * ((n + Y).choose j : ℚ) =
            ∑ j ∈ range M, (fwdDiffZ j f 0 : ℚ) * ((n + Y).choose j : ℚ) := by
          refine sum_subset (range_mono hny_le) fun j _ hj => ?_
          rw [mem_range] at hj
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
        rw [hpad1, ← Finset.sum_range_add_sum_Ico
          (fun j => (fwdDiffZ j f 0 : ℚ) * ((n + Y).choose j : ℚ)) hk_le]
        ring
      have hf2 : (f (n : ℤ) : ℚ) - F.eval (n : ℚ) =
          ∑ j ∈ Ico k M, (fwdDiffZ j f 0 : ℚ) * (n.choose j : ℚ) := by
        rw [newton_eval_nat f n]
        unfold F newtonPoly
        rw [show (∑ j ∈ range k, Polynomial.C (fwdDiffZ j f 0 : ℚ) * binomPoly j).eval (n : ℚ) =
            ∑ j ∈ range k, (Polynomial.C (fwdDiffZ j f 0 : ℚ) * binomPoly j).eval (n : ℚ) from
            map_sum (Polynomial.evalRingHom (n : ℚ)) _ _]
        simp_rw [Polynomial.eval_mul, Polynomial.eval_C, binomPoly_eval_nat]
        push_cast
        have hpad : ∑ j ∈ range (n + 1), (fwdDiffZ j f 0 : ℚ) * (n.choose j : ℚ) =
            ∑ j ∈ range M, (fwdDiffZ j f 0 : ℚ) * (n.choose j : ℚ) := by
          refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
          rw [mem_range] at hj
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
        rw [hpad, ← Finset.sum_range_add_sum_Ico
          (fun j => (fwdDiffZ j f 0 : ℚ) * (n.choose j : ℚ)) hk_le]
        ring
      have hsub := congrArg₂ (· - ·) hf2 hf1
      have h0 : (f (n : ℤ) : ℚ) - (f ((n + Y : ℕ) : ℤ) : ℚ) = 0 := by rw [hperY]; ring
      have hneg_sum : ∑ x ∈ Ico k M, (fwdDiffZ x f 0 : ℚ) * ((n.choose x : ℚ) - ((n + Y).choose x : ℚ)) =
          -∑ j ∈ Ico k M, (fwdDiffZ j f 0 : ℚ) * (((n + Y).choose j : ℚ) - (n.choose j : ℚ)) := by
        rw [← Finset.sum_neg_distrib]
        exact sum_congr rfl fun x _ => by ring
      simp_rw [← sum_sub_distrib, ← mul_sub] at hsub
      rw [hneg_sum] at hsub
      linarith [hsub, h0]
    rw [hQeval, hdiff, neg_div, Finset.sum_div]
    refine MemLocPow.neg (MemLocPow.sum hp _ _ fun j hj => ?_)
    have hjk : k ≤ j := (mem_Ico.mp hj).1
    have hjp : p ≤ j := by
      have : p ≤ k := by
        have := Nat.mul_div_le k p
        have : p * 1 ≤ p * (k / p) := Nat.mul_le_mul_left p hm
        omega
      omega
    rcases lcmUpto_mul_binomPoly_divided_int j n (n + Y) (Nat.lt_add_of_pos_right hYpos) with ⟨zdiv, hzdiv⟩
    have hYsub : ((n + Y : ℕ) : ℚ) - (n : ℚ) = (Y : ℚ) := by push_cast; ring
    rw [hYsub] at hzdiv
    have hdj : (p : ℤ) ^ ((j - 1 + (p - 2)) / (p - 1)) ∣ fwdDiffZ j f 0 :=
      fwdDiffZ_periodic_dvd hp hper hmod j (le_trans (le_trans (by decide : 1 ≤ 2) hp.two_le) hjp)
    have hval : (Nat.lcmUpto j).factorization p = Nat.log p j :=
      Nat.factorization_lcmUpto j hp
    have hb_mul : (p - 1) * Nat.log p j ≤ p ^ Nat.log p j - 1 := by
      have : ∀ b : ℕ, (p - 1) * b ≤ p ^ b - 1 := fun b => by
        induction b with
        | zero => simp
        | succ b ihb =>
          have h1p : 1 ≤ p ^ b := Nat.one_le_pow b p hp.pos
          have h2p : p ^ (b + 1) = p * p ^ b := by ring
          have hp' : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
          have hpm' : (1 : ℤ) ≤ (p ^ b : ℕ) := by exact_mod_cast h1p
          have hp1' : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by have := hp.two_le; omega
          have hih' : ((p : ℤ) - 1) * (b : ℤ) ≤ ((p ^ b : ℕ) : ℤ) - 1 := by
            have : ((p - 1 : ℕ) : ℤ) * (b : ℤ) ≤ ((p ^ b - 1 : ℕ) : ℤ) := by exact_mod_cast ihb
            rwa [hp1', Nat.cast_sub h1p, Nat.cast_one] at this
          have hsub' : ((p ^ (b + 1) - 1 : ℕ) : ℤ) = (p : ℤ) * ((p ^ b : ℕ) : ℤ) - 1 := by
            have : 1 ≤ p ^ (b + 1) := by rw [h2p]; exact Nat.mul_pos hp.pos h1p
            rw [Nat.cast_sub this, h2p]; push_cast; ring
          have hgoal' : (((p - 1) * (b + 1) : ℕ) : ℤ) ≤ ((p ^ (b + 1) - 1 : ℕ) : ℤ) := by
            rw [Nat.cast_mul, hp1', hsub']
            have hstep : (p : ℤ) * (((p : ℤ) - 1) * (b : ℤ)) ≤ (p : ℤ) * (((p ^ b : ℕ) : ℤ) - 1) :=
              mul_le_mul_of_nonneg_left hih' (by omega)
            have h1' : ((p : ℤ) - 1) * (b : ℤ) ≤ (p : ℤ) * (((p : ℤ) - 1) * (b : ℤ)) :=
              le_mul_of_one_le_left (mul_nonneg (by omega) (Nat.cast_nonneg b)) (by omega)
            rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
            linarith [hstep, h1']
          exact_mod_cast hgoal'
      exact this (Nat.log p j)
    have hpb : p ^ Nat.log p j ≤ j := Nat.pow_log_le_self p (by have := hp.two_le; omega)
    have h1 : (p - 1) * Nat.log p j ≤ j - 1 := by
      have := Nat.sub_le_sub_right hpb 1
      exact hb_mul.trans this
    have h3 : Nat.log p j ≤ (j - 1 + (p - 2)) / (p - 1) :=
      (Nat.le_div_iff_mul_le (by have := hp.two_le; omega)).mpr (by rw [mul_comm]; exact h1.trans (Nat.le_add_right _ _))
    have hexp : m - 1 + (Nat.lcmUpto j).factorization p ≤ (j - 1 + (p - 2)) / (p - 1) := by
      rw [hval]
      have h1 := ceil_div_sub_log_ge hp.two_le hjp
      have h2 : m ≤ j / p := Nat.div_le_div_right hjk
      omega
    apply MemLocPow.memLocPow_of_int_mul_nat hp (Nat.lcmUpto_ne_zero j)
    refine ⟨fwdDiffZ j f 0 * zdiv, ?_, dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow (p : ℤ) hexp) hdj) zdiv⟩
    calc (fwdDiffZ j f 0 : ℚ) * (((n + Y).choose j : ℚ) - (n.choose j : ℚ)) / (Y : ℚ) * (Nat.lcmUpto j : ℚ)
        = (fwdDiffZ j f 0 : ℚ) * ((Nat.lcmUpto j : ℚ) * (((n + Y).choose j : ℚ) - (n.choose j : ℚ)) / (Y : ℚ)) := by ring
      _ = (fwdDiffZ j f 0 : ℚ) * (zdiv : ℚ) := by rw [← hzdiv]; ring
      _ = _ := by push_cast; ring
  rw [← hQ0]
  have := MemLocPow.sub hp hQY htail
  simpa using this

end MellinBarriers
