import Mathlib
import MellinBarriers.Defs
import MellinBarriers.PrimeBounds
import MellinBarriers.Mertens
import MellinBarriers.FiniteDiff
import MellinBarriers.Legendre
import MellinBarriers.CornerZeros
import MellinBarriers.CornerVanishing
import MellinBarriers.FractionalCongruence

/-!
# Main Theorems: Absolute Mellin Lower Bound and Surviving Logarithms

Formalizes Section 5 of the paper:
- `invNumPoly_coeff_minimal`: `[z^(k-1)] V₀(z) = (-1)^k λ(X^k)` for minimal `k`.
- `exists_minimal_moment`: when `Q ≠ 0`, there is a minimal `k` with `2 ≤ k ≤ 2N - 1`
  and `λ(X^k) ≠ 0`.
- `integrableOn_absMellin` & `abs_signedMellin_eq_absMellin`.
- `abs_mass_le_exp_mul_mellin`: Lemma~\ref{lem:abs-bounds}(1), `|Q| ≤ exp(C₁ N) M_h`.
- `mellin_ge_of_delta`: Lemma~\ref{lem:abs-bounds}(2).
- `neg_log_mellin_le`: Lemma~\ref{lem:abs-bounds}(3).
- `integer_grid_mellin_lower_bound` & `integer_grid_signed_lower_bound`: Theorem~\ref{th:integer-mellin}.
- `fractional_grid_surviving_logs` & `fractional_grid_signed_surviving_logs`: Theorem~\ref{th:fractional}.
-/

open Finset BigOperators Real MeasureTheory

namespace MellinBarriers

/-! ### Part 1: Minimal moment and `invNumPoly` coefficients -/

lemma poly_geom_trunc (a : ℚ) (m : ℕ) :
    let u : Polynomial ℚ := -Polynomial.C a * Polynomial.X
    (1 - u) * (∑ r ∈ range (m + 1), u ^ r) = 1 - u ^ (m + 1) := by
  intro u
  rw [mul_comm]
  exact geom_sum_mul_neg u (m + 1)

lemma poly_geom_trunc_sq (a : ℚ) (m : ℕ) :
    let u : Polynomial ℚ := -Polynomial.C a * Polynomial.X
    (1 - u) ^ 2 * (∑ r ∈ range (m + 1), ((r + 1 : ℕ) : Polynomial ℚ) * u ^ r) =
      1 - ((m + 2 : ℕ) : Polynomial ℚ) * u ^ (m + 1) +
        ((m + 1 : ℕ) : Polynomial ℚ) * u ^ (m + 2) := by
  intro u
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

/-- Exact partial-fraction identity for `X * invNumPoly M` in `Polynomial ℚ`. -/
lemma X_mul_invNumPoly_eq {N : ℕ} (M : MatrixData N) :
    Polynomial.X * invNumPoly M =
      ∑ i : Fin N, (∏ l ∈ univ.erase i, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X) ^ 2) *
        (Polynomial.C (poleCoeff M i) * (1 + Polynomial.C (idx i : ℚ) * Polynomial.X) +
          Polynomial.C (diag M i : ℚ) * Polynomial.X) := by
  have hterm : ∀ i j : Fin N,
      Polynomial.X *
        (Polynomial.C (M.c i j : ℚ) *
          (∏ l ∈ univ.erase i, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X)) *
          (∏ l ∈ univ.erase j, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X))) =
      if i = j then
        Polynomial.C (M.c i i : ℚ) * Polynomial.X *
          ∏ l ∈ univ.erase i, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X) ^ 2
      else
        (Polynomial.C ((M.c i j : ℚ) / ((idx j : ℚ) - (idx i : ℚ))) *
          (∏ l ∈ univ.erase i, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X) ^ 2) *
          (1 + Polynomial.C (idx i : ℚ) * Polynomial.X)) +
        (Polynomial.C ((M.c i j : ℚ) / ((idx i : ℚ) - (idx j : ℚ))) *
          (∏ l ∈ univ.erase j, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X) ^ 2) *
          (1 + Polynomial.C (idx j : ℚ) * Polynomial.X)) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; rw [Finset.prod_pow]; ring
    · simp only [if_neg hij]
      have hne := idx_sub_ne hij
      have hne' := idx_sub_ne (Ne.symm hij)
      set Pi := ∏ l ∈ univ.erase i, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X)
      set Pj := ∏ l ∈ univ.erase j, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X)
      have hfi : Pi * (1 + Polynomial.C (idx i : ℚ) * Polynomial.X) =
          ∏ l : Fin N, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X) := by
        rw [mul_comm]; exact Finset.mul_prod_erase univ _ (mem_univ i)
      have hfj : Pj * (1 + Polynomial.C (idx j : ℚ) * Polynomial.X) =
          ∏ l : Fin N, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X) := by
        rw [mul_comm]; exact Finset.mul_prod_erase univ _ (mem_univ j)
      have hpi2 : Pi ^ 2 * (1 + Polynomial.C (idx i : ℚ) * Polynomial.X) =
          Pi * Pj * (1 + Polynomial.C (idx j : ℚ) * Polynomial.X) := by
        calc Pi ^ 2 * (1 + Polynomial.C (idx i : ℚ) * Polynomial.X)
            = Pi * (Pi * (1 + Polynomial.C (idx i : ℚ) * Polynomial.X)) := by ring
          _ = Pi * (Pj * (1 + Polynomial.C (idx j : ℚ) * Polynomial.X)) := by rw [hfi, hfj]
          _ = _ := by ring
      have hpj2 : Pj ^ 2 * (1 + Polynomial.C (idx j : ℚ) * Polynomial.X) =
          Pi * Pj * (1 + Polynomial.C (idx i : ℚ) * Polynomial.X) := by
        calc Pj ^ 2 * (1 + Polynomial.C (idx j : ℚ) * Polynomial.X)
            = Pj * (Pj * (1 + Polynomial.C (idx j : ℚ) * Polynomial.X)) := by ring
          _ = Pj * (Pi * (1 + Polynomial.C (idx i : ℚ) * Polynomial.X)) := by rw [hfj, hfi]
          _ = _ := by ring
      have hlin :
          Polynomial.C ((M.c i j : ℚ) / ((idx j : ℚ) - (idx i : ℚ))) *
            (1 + Polynomial.C (idx j : ℚ) * Polynomial.X) +
          Polynomial.C ((M.c i j : ℚ) / ((idx i : ℚ) - (idx j : ℚ))) *
            (1 + Polynomial.C (idx i : ℚ) * Polynomial.X) =
          Polynomial.C (M.c i j : ℚ) * Polynomial.X := by
        have h1 : (M.c i j : ℚ) / ((idx j : ℚ) - (idx i : ℚ)) +
            (M.c i j : ℚ) / ((idx i : ℚ) - (idx j : ℚ)) = 0 := by
          field_simp [hne, hne']; ring
        have h2 : (M.c i j : ℚ) / ((idx j : ℚ) - (idx i : ℚ)) * (idx j : ℚ) +
            (M.c i j : ℚ) / ((idx i : ℚ) - (idx j : ℚ)) * (idx i : ℚ) = (M.c i j : ℚ) := by
          field_simp [hne, hne']; ring
        calc _ = Polynomial.C ((M.c i j : ℚ) / ((idx j : ℚ) - (idx i : ℚ)) +
                    (M.c i j : ℚ) / ((idx i : ℚ) - (idx j : ℚ))) +
                  Polynomial.C ((M.c i j : ℚ) / ((idx j : ℚ) - (idx i : ℚ)) * (idx j : ℚ) +
                    (M.c i j : ℚ) / ((idx i : ℚ) - (idx j : ℚ)) * (idx i : ℚ)) * Polynomial.X := by
                simp only [map_add, map_mul]; ring
          _ = Polynomial.C (M.c i j : ℚ) * Polynomial.X := by rw [h1, h2]; simp
      rw [show (∏ l ∈ univ.erase i, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X) ^ 2) = Pi ^ 2 from
            Finset.prod_pow _ _ _,
          show (∏ l ∈ univ.erase j, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X) ^ 2) = Pj ^ 2 from
            Finset.prod_pow _ _ _]
      rw [show Polynomial.C ((M.c i j : ℚ) / ((idx j : ℚ) - (idx i : ℚ))) * Pi ^ 2 *
            (1 + Polynomial.C (idx i : ℚ) * Polynomial.X) =
            Polynomial.C ((M.c i j : ℚ) / ((idx j : ℚ) - (idx i : ℚ))) *
            (Pi ^ 2 * (1 + Polynomial.C (idx i : ℚ) * Polynomial.X)) by ring,
          show Polynomial.C ((M.c i j : ℚ) / ((idx i : ℚ) - (idx j : ℚ))) * Pj ^ 2 *
            (1 + Polynomial.C (idx j : ℚ) * Polynomial.X) =
            Polynomial.C ((M.c i j : ℚ) / ((idx i : ℚ) - (idx j : ℚ))) *
            (Pj ^ 2 * (1 + Polynomial.C (idx j : ℚ) * Polynomial.X)) by ring,
          hpi2, hpj2]
      calc Polynomial.X * (Polynomial.C (M.c i j : ℚ) * Pi * Pj)
          = (Pi * Pj) * (Polynomial.C (M.c i j : ℚ) * Polynomial.X) := by ring
        _ = (Pi * Pj) * _ := by rw [← hlin]
        _ = _ := by ring
  unfold invNumPoly
  simp_rw [Finset.mul_sum, hterm]
  have h1 : ∀ i j : Fin N,
      (if i = j then
        Polynomial.C (M.c i i : ℚ) * Polynomial.X *
          ∏ l ∈ univ.erase i, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X) ^ 2
      else
        Polynomial.C ((M.c i j : ℚ) / ((idx j : ℚ) - (idx i : ℚ))) *
          (∏ l ∈ univ.erase i, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X) ^ 2) *
          (1 + Polynomial.C (idx i : ℚ) * Polynomial.X) +
        Polynomial.C ((M.c i j : ℚ) / ((idx i : ℚ) - (idx j : ℚ))) *
          (∏ l ∈ univ.erase j, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X) ^ 2) *
          (1 + Polynomial.C (idx j : ℚ) * Polynomial.X)) =
      (if i = j then
        Polynomial.C (diag M i : ℚ) * Polynomial.X *
          ∏ l ∈ univ.erase i, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X) ^ 2
      else 0) +
      (if i = j then 0 else
        Polynomial.C ((M.c i j : ℚ) / ((idx j : ℚ) - (idx i : ℚ))) *
          (∏ l ∈ univ.erase i, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X) ^ 2) *
          (1 + Polynomial.C (idx i : ℚ) * Polynomial.X)) +
      (if i = j then 0 else
        Polynomial.C ((M.c i j : ℚ) / ((idx i : ℚ) - (idx j : ℚ))) *
          (∏ l ∈ univ.erase j, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X) ^ 2) *
          (1 + Polynomial.C (idx j : ℚ) * Polynomial.X)) := fun i j => by
    by_cases h : i = j <;> simp [h, diag]
  simp_rw [h1, Finset.sum_add_distrib]
  have hdiag_sum :
      ∑ i : Fin N, ∑ j : Fin N,
        (if i = j then
          Polynomial.C (diag M i : ℚ) * Polynomial.X *
            ∏ l ∈ univ.erase i, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X) ^ 2
        else 0) =
      ∑ i : Fin N,
        (∏ l ∈ univ.erase i, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X) ^ 2) *
          (Polynomial.C (diag M i : ℚ) * Polynomial.X) :=
    sum_congr rfl fun i _ => by simp [mul_comm]
  have hoff_sum :
      (∑ i : Fin N, ∑ j : Fin N,
        (if i = j then 0 else
          Polynomial.C ((M.c i j : ℚ) / ((idx j : ℚ) - (idx i : ℚ))) *
            (∏ l ∈ univ.erase i, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X) ^ 2) *
            (1 + Polynomial.C (idx i : ℚ) * Polynomial.X))) +
      (∑ i : Fin N, ∑ j : Fin N,
        (if i = j then 0 else
          Polynomial.C ((M.c i j : ℚ) / ((idx i : ℚ) - (idx j : ℚ))) *
            (∏ l ∈ univ.erase j, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X) ^ 2) *
            (1 + Polynomial.C (idx j : ℚ) * Polynomial.X))) =
      ∑ i : Fin N,
        (∏ l ∈ univ.erase i, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X) ^ 2) *
          (Polynomial.C (poleCoeff M i) * (1 + Polynomial.C (idx i : ℚ) * Polynomial.X)) := by
    rw [Finset.sum_comm (s := univ) (t := univ) (f := fun i j =>
      if i = j then 0 else
        Polynomial.C ((M.c i j : ℚ) / ((idx i : ℚ) - (idx j : ℚ))) *
          (∏ l ∈ univ.erase j, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X) ^ 2) *
          (1 + Polynomial.C (idx j : ℚ) * Polynomial.X))]
    rw [← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← sum_erase_add _ _ (mem_univ i)]
    simp only [ite_true, add_zero]
    unfold poleCoeff; rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hne := (ne_of_mem_erase hj).symm
    simp only [if_neg hne, if_neg hne.symm]
    rw [show ((M.c i j + M.c j i : ℤ) : ℚ) / ((idx j : ℚ) - (idx i : ℚ)) =
        (M.c i j : ℚ) / ((idx j : ℚ) - (idx i : ℚ)) +
        (M.c j i : ℚ) / ((idx j : ℚ) - (idx i : ℚ)) by push_cast; ring, map_add]
    ring
  rw [add_assoc, hoff_sum, hdiag_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => by ring

/-- Exact coefficient formula: for `k ≥ 1` with `λ(X^r) = 0` for all `r < k`,
`(invNumPoly M).coeff (k - 1) = (-1)^k * λ(X^k)`. -/
theorem invNumPoly_coeff_minimal {N k : ℕ} (M : MatrixData N) (hk : 1 ≤ k)
    (hmin : ∀ r < k, lamPoly M (Polynomial.X ^ r) = 0) :
    (invNumPoly M).coeff (k - 1) = (-1 : ℚ) ^ k * lamPoly M (Polynomial.X ^ k) := by
  set D : Polynomial ℚ := ∏ l : Fin N, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X) ^ 2
  set S : Polynomial ℚ :=
    ∑ r ∈ range (k + 1), Polynomial.C ((-1 : ℚ) ^ r * lamPoly M (Polynomial.X ^ r)) * Polynomial.X ^ r
  have hS_eq : S = Polynomial.C ((-1 : ℚ) ^ k * lamPoly M (Polynomial.X ^ k)) * Polynomial.X ^ k := by
    unfold S
    rw [Finset.sum_eq_single k]
    · intro r hr hne
      simp [hmin r (by have := mem_range.mp hr; omega)]
    · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
  have hdiff_dvd : Polynomial.X ^ (k + 1) ∣ (Polynomial.X * invNumPoly M - S * D) := by
    have hD_fact : ∀ i : Fin N,
        D = (∏ l ∈ univ.erase i, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X) ^ 2) *
          (1 + Polynomial.C (idx i : ℚ) * Polynomial.X) ^ 2 := fun i => by
      unfold D; rw [mul_comm]; exact (Finset.mul_prod_erase univ _ (mem_univ i)).symm
    have hS_split : S =
        ∑ i : Fin N,
          (Polynomial.C (poleCoeff M i) *
              (∑ r ∈ range (k + 1), (-Polynomial.C (idx i : ℚ) * Polynomial.X) ^ r) +
            Polynomial.C (diag M i : ℚ) * Polynomial.X *
              (∑ r ∈ range k, ((r + 1 : ℕ) : Polynomial ℚ) *
                (-Polynomial.C (idx i : ℚ) * Polynomial.X) ^ r)) := by
      have hlam_r : ∀ r : ℕ,
          Polynomial.C ((-1 : ℚ) ^ r * lamPoly M (Polynomial.X ^ r)) * Polynomial.X ^ r =
          ∑ i : Fin N,
            (Polynomial.C (poleCoeff M i) * (-Polynomial.C (idx i : ℚ) * Polynomial.X) ^ r +
              if 1 ≤ r then
                Polynomial.C (diag M i : ℚ) * Polynomial.X *
                  ((r : ℕ) : Polynomial ℚ) * (-Polynomial.C (idx i : ℚ) * Polynomial.X) ^ (r - 1)
              else 0) := by
        intro r
        unfold lamPoly; rw [Finset.mul_sum, map_sum, Finset.sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_X_pow]
        by_cases hr : r = 0
        · subst hr; simp
        · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
          simp only [if_pos hr1, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X]
          have hpow : (-1 : ℚ) ^ r * (idx i : ℚ) ^ r = (-(idx i : ℚ)) ^ r := by
            rw [← mul_pow]; ring
          have hpow' : (-1 : ℚ) ^ r * (idx i : ℚ) ^ (r - 1) = -(-(idx i : ℚ)) ^ (r - 1) := by
            have : (-1 : ℚ) ^ r = -(-1 : ℚ) ^ (r - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ]; ring
            rw [this, neg_mul, ← mul_pow]; ring
          have h1 : Polynomial.C ((-1 : ℚ) ^ r * (poleCoeff M i * (idx i : ℚ) ^ r -
              (diag M i : ℚ) * ((r : ℚ) * (idx i : ℚ) ^ (r - 1)))) =
              Polynomial.C (poleCoeff M i) * Polynomial.C (-(idx i : ℚ)) ^ r +
              Polynomial.C (diag M i : ℚ) * ((r : ℕ) : Polynomial ℚ) *
                Polynomial.C (-(idx i : ℚ)) ^ (r - 1) := by
            rw [show (-1 : ℚ) ^ r * (poleCoeff M i * (idx i : ℚ) ^ r -
                (diag M i : ℚ) * ((r : ℚ) * (idx i : ℚ) ^ (r - 1))) =
                poleCoeff M i * (-(idx i : ℚ)) ^ r +
                (diag M i : ℚ) * (r : ℚ) * (-(idx i : ℚ)) ^ (r - 1) by
              calc _ = poleCoeff M i * ((-1 : ℚ) ^ r * (idx i : ℚ) ^ r) -
                    (diag M i : ℚ) * (r : ℚ) * ((-1 : ℚ) ^ r * (idx i : ℚ) ^ (r - 1)) := by ring
                _ = _ := by rw [hpow, hpow']; ring]
            simp [map_add, map_mul, map_pow]
          rw [h1, add_mul]; congr 1
          · rw [show (-Polynomial.C (idx i : ℚ) * Polynomial.X) ^ r =
                Polynomial.C (-(idx i : ℚ)) ^ r * Polynomial.X ^ r by
              rw [mul_pow, map_neg]]; ring
          · rw [show Polynomial.X ^ r = Polynomial.X * Polynomial.X ^ (r - 1) by
              conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ']]
            rw [show (-Polynomial.C (idx i : ℚ) * Polynomial.X) ^ (r - 1) =
                Polynomial.C (-(idx i : ℚ)) ^ (r - 1) * Polynomial.X ^ (r - 1) by
              rw [mul_pow, map_neg]]; ring
      unfold S
      simp_rw [hlam_r]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
      rw [Finset.sum_range_succ']
      simp only [show ¬ 1 ≤ 0 by omega, ite_false, add_zero, Finset.mul_sum]
      refine sum_congr rfl fun r _ => ?_
      simp only [show 1 ≤ r + 1 by omega, ite_true, Nat.add_sub_cancel]; push_cast; ring
    rw [X_mul_invNumPoly_eq, hS_split, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    rw [hD_fact i]
    set Pi2 : Polynomial ℚ := ∏ l ∈ univ.erase i, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X) ^ 2
    set u : Polynomial ℚ := -Polynomial.C (idx i : ℚ) * Polynomial.X
    have h1mu : 1 - u = 1 + Polynomial.C (idx i : ℚ) * Polynomial.X := by simp [u]
    have he_diff : (1 - u) - (1 - u) ^ 2 * (∑ r ∈ range (k + 1), u ^ r) = (1 - u) * u ^ (k + 1) := by
      have hg := poly_geom_trunc (idx i : ℚ) k
      change (1 - u) * (∑ r ∈ range (k + 1), u ^ r) = 1 - u ^ (k + 1) at hg
      calc (1 - u) - (1 - u) ^ 2 * (∑ r ∈ range (k + 1), u ^ r)
          = (1 - u) * (1 - (1 - u) * (∑ r ∈ range (k + 1), u ^ r)) := by ring
        _ = (1 - u) * (1 - (1 - u ^ (k + 1))) := by rw [hg]
        _ = _ := by ring
    have hd_diff : Polynomial.X - Polynomial.X * (1 - u) ^ 2 *
        (∑ r ∈ range k, ((r + 1 : ℕ) : Polynomial ℚ) * u ^ r) =
        Polynomial.X * (((k + 1 : ℕ) : Polynomial ℚ) * u ^ k -
          ((k : ℕ) : Polynomial ℚ) * u ^ (k + 1)) := by
      have hg := poly_geom_trunc_sq (idx i : ℚ) (k - 1)
      have hkm : k - 1 + 1 = k := Nat.sub_add_cancel hk
      have hkm2 : k - 1 + 2 = k + 1 := by omega
      change (1 - u) ^ 2 * (∑ r ∈ range (k - 1 + 1), ((r + 1 : ℕ) : Polynomial ℚ) * u ^ r) =
          1 - ((k - 1 + 2 : ℕ) : Polynomial ℚ) * u ^ (k - 1 + 1) +
          ((k - 1 + 1 : ℕ) : Polynomial ℚ) * u ^ (k - 1 + 2) at hg
      rw [hkm, hkm2] at hg
      rw [mul_assoc Polynomial.X, hg]; ring
    have hrew :
        Pi2 * (Polynomial.C (poleCoeff M i) * (1 - u) + Polynomial.C (diag M i : ℚ) * Polynomial.X) -
        (Polynomial.C (poleCoeff M i) * (∑ r ∈ range (k + 1), u ^ r) +
          Polynomial.C (diag M i : ℚ) * Polynomial.X * (∑ r ∈ range k, ((r + 1 : ℕ) : Polynomial ℚ) * u ^ r)) *
          (Pi2 * (1 - u) ^ 2) =
        Pi2 * (Polynomial.C (poleCoeff M i) * ((1 - u) - (1 - u) ^ 2 * (∑ r ∈ range (k + 1), u ^ r)) +
          Polynomial.C (diag M i : ℚ) * (Polynomial.X - Polynomial.X * (1 - u) ^ 2 *
            (∑ r ∈ range k, ((r + 1 : ℕ) : Polynomial ℚ) * u ^ r))) := by ring
    rw [← h1mu, hrew, he_diff, hd_diff]
    have hu_dvd : Polynomial.X ^ (k + 1) ∣ u ^ (k + 1) := by
      have : u ^ (k + 1) = (-Polynomial.C (idx i : ℚ)) ^ (k + 1) * Polynomial.X ^ (k + 1) :=
        mul_pow (-Polynomial.C (idx i : ℚ)) Polynomial.X (k + 1)
      rw [this]; exact dvd_mul_left _ _
    have hu_dvd' : Polynomial.X ^ (k + 1) ∣ Polynomial.X * u ^ k := by
      have : u ^ k = (-Polynomial.C (idx i : ℚ)) ^ k * Polynomial.X ^ k :=
        mul_pow (-Polynomial.C (idx i : ℚ)) Polynomial.X k
      rw [this, show Polynomial.X * ((-Polynomial.C (idx i : ℚ)) ^ k * Polynomial.X ^ k) =
        (-Polynomial.C (idx i : ℚ)) ^ k * Polynomial.X ^ (k + 1) by rw [pow_succ']; ring]
      exact dvd_mul_left _ _
    refine dvd_mul_of_dvd_right (dvd_add ?_ ?_) _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hu_dvd _) _
    · refine dvd_mul_of_dvd_right ?_ _
      have : Polynomial.X * (((k + 1 : ℕ) : Polynomial ℚ) * u ^ k -
          ((k : ℕ) : Polynomial ℚ) * u ^ (k + 1)) =
          ((k + 1 : ℕ) : Polynomial ℚ) * (Polynomial.X * u ^ k) -
          Polynomial.X * ((k : ℕ) : Polynomial ℚ) * u ^ (k + 1) := by ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hu_dvd' _) (dvd_mul_of_dvd_right hu_dvd _)
  rcases hdiff_dvd with ⟨Q, hQ⟩
  have hc : (Polynomial.X * invNumPoly M - S * D).coeff k = 0 := by
    rw [hQ, Polynomial.coeff_X_pow_mul']
    simp
  rw [Polynomial.coeff_sub] at hc
  have hL : (Polynomial.X * invNumPoly M).coeff k = (invNumPoly M).coeff (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    exact Polynomial.coeff_X_mul _ _
  have hR : (S * D).coeff k = (-1 : ℚ) ^ k * lamPoly M (Polynomial.X ^ k) := by
    rw [hS_eq, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    simp only [le_refl, ite_true, Nat.sub_self]
    have hD0 : D.coeff 0 = 1 := by
      unfold D; rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      exact Finset.prod_eq_one fun _ _ => by simp
    rw [hD0, mul_one]
  linarith [hc, hL, hR]

/-- When `Q ≠ 0`, `invNumPoly M ≠ 0` and there exists a least `k` with `2 ≤ k ≤ 2N - 1`
and `λ(X^k) ≠ 0`. -/
theorem exists_minimal_moment {N : ℕ} (M : MatrixData N) (hQ : mass M ≠ 0) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ 2 * N - 1 ∧
      lamPoly M (Polynomial.X ^ k) ≠ 0 ∧
      ∀ r < k, lamPoly M (Polynomial.X ^ r) = 0 := by
  have hinv_ne : invNumPoly M ≠ 0 := by
    intro h0
    have hdiag0 : ∀ i : Fin N, diag M i = 0 := by
      intro i
      have hi_ne : (idx i : ℚ) ≠ 0 := by exact_mod_cast (idx_pos i).ne'
      have heval := congrArg (Polynomial.eval (-(1 / (idx i : ℚ)))) (X_mul_invNumPoly_eq M)
      rw [h0, mul_zero, Polynomial.eval_zero, ← Polynomial.coe_evalRingHom, map_sum] at heval
      simp only [Polynomial.coe_evalRingHom] at heval
      rw [Finset.sum_eq_single i] at heval
      · have hfac0 : (1 + Polynomial.C (idx i : ℚ) * Polynomial.X).eval (-(1 / (idx i : ℚ))) = 0 := by
          simp [hi_ne]
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, hfac0,
          mul_zero, zero_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod,
          Polynomial.eval_pow] at heval
        have hprod_ne : (∏ l ∈ univ.erase i,
            (1 + (idx l : ℚ) * -(1 / (idx i : ℚ))) ^ 2) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l hl => pow_ne_zero 2 fun hz => by
            have hne := idx_sub_ne (ne_of_mem_erase hl)
            have : (idx i : ℚ) - (idx l : ℚ) = 0 := by
              have := congrArg (· * (idx i : ℚ)) hz
              field_simp [hi_ne] at this; linarith
            exact hne this
        have hxi_ne : (-(1 / (idx i : ℚ)) : ℚ) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero hi_ne)
        have hdi0 : (diag M i : ℚ) = 0 := by
          rcases mul_eq_zero.mp heval.symm with h1 | h2
          · exact absurd h1 hprod_ne
          · rcases mul_eq_zero.mp h2 with h3 | h4
            · exact h3
            · exact absurd h4 hxi_ne
        exact_mod_cast hdi0
      · intro j _ hji
        have hfac0 : (1 + Polynomial.C (idx i : ℚ) * Polynomial.X).eval (-(1 / (idx i : ℚ))) = 0 := by
          simp [hi_ne]
        simp only [Polynomial.eval_mul]
        have hp0 : Polynomial.eval (-(1 / (idx i : ℚ)))
            (∏ l ∈ univ.erase j, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X) ^ 2) = 0 := by
          rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero (mem_erase.mpr ⟨hji.symm, mem_univ i⟩) (by
            simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            have : (1 + (idx i : ℚ) * -(1 / (idx i : ℚ))) = 0 := by field_simp [hi_ne]; ring
            rw [this, zero_pow (by norm_num)])
        rw [hp0, zero_mul]
      · intro hnot; exact absurd (mem_univ i) hnot
    exact hQ (by unfold mass; exact Finset.sum_eq_zero fun i _ => hdiag0 i)
  have hN1 : 1 ≤ N := by
    by_contra h0; push Not at h0
    have : N = 0 := by omega
    subst this; exact hQ (by simp [mass])
  have hex : ∃ r : ℕ, lamPoly M (Polynomial.X ^ r) ≠ 0 := by
    by_contra hnone; push Not at hnone
    apply hinv_ne
    ext m
    rw [Polynomial.coeff_zero]
    have := invNumPoly_coeff_minimal M (k := m + 1) (by omega) fun r _ => hnone r
    simpa [hnone (m + 1)] using this
  classical
  set k := Nat.find hex
  have hk_ne : lamPoly M (Polynomial.X ^ k) ≠ 0 := Nat.find_spec hex
  have hk_min : ∀ r < k, lamPoly M (Polynomial.X ^ r) = 0 := fun r hr =>
    not_not.mp (Nat.find_min hex hr)
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt; push Not at hlt
    interval_cases k
    · exact hk_ne (by simpa using lamPoly_one M)
    · exact hk_ne (by simpa using lamPoly_X M)
  have hk_le : k ≤ 2 * N - 1 := by
    by_contra hgt; push Not at hgt
    apply hinv_ne
    ext m
    rw [Polynomial.coeff_zero]
    by_cases hm : m ≤ 2 * N - 2
    · have h1 := invNumPoly_coeff_minimal M (k := m + 1) (by omega)
        fun r hr => hk_min r (by omega)
      simpa [hk_min (m + 1) (by omega)] using h1
    · -- `invNumPoly M` has `natDegree ≤ 2N - 2` since each term has degree `≤ (N-1)+(N-1)`
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hdeg : (invNumPoly M).natDegree ≤ 2 * N - 2 := by
        unfold invNumPoly
        have hprod_deg : ∀ i : Fin N,
            (∏ l ∈ univ.erase i, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X)).natDegree ≤ N - 1 := fun i => by
          calc _ ≤ ∑ l ∈ univ.erase i, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X).natDegree :=
                  Polynomial.natDegree_prod_le _ _
            _ ≤ ∑ _l ∈ univ.erase i, 1 := Finset.sum_le_sum (f := fun l => (1 + Polynomial.C (idx l : ℚ) * Polynomial.X).natDegree) fun l _ =>
                  (Polynomial.natDegree_add_le _ _).trans
                    (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
            _ = N - 1 := by simp [card_erase_of_mem (mem_univ i)]
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ => ?_)
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
        calc _ ≤ (Polynomial.C (M.c i j : ℚ) *
                ∏ l ∈ univ.erase i, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X)).natDegree +
              (∏ l ∈ univ.erase j, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X)).natDegree :=
                Polynomial.natDegree_mul_le
          _ ≤ (N - 1) + (N - 1) := Nat.add_le_add
                ((Polynomial.natDegree_C_mul_le _ _).trans (hprod_deg i)) (hprod_deg j)
          _ = 2 * N - 2 := by omega
      omega
  exact ⟨k, hk_ge2, hk_le, hk_ne, hk_min⟩

/-! ### Part 2: Decay and integrability of `ratFun M` -/

lemma ratFun_continuousOn {N : ℕ} (M : MatrixData N) :
    ContinuousOn (ratFun M) (Set.Ici 0) := by
  unfold ratFun
  have hsum : ∀ (s : Finset (Fin N)) (f : Fin N → ℝ → ℝ),
      (∀ i ∈ s, ContinuousOn (f i) (Set.Ici 0)) →
      ContinuousOn (fun x => ∑ i ∈ s, f i x) (Set.Ici 0) := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (mem_insert_self _ _)).add (ih fun i hi => hf i (mem_insert_of_mem hi))
  refine hsum univ _ fun i _ => hsum univ _ fun j _ => ?_
  refine ContinuousOn.div continuousOn_const ?_ ?_
  · exact (continuousOn_id.add continuousOn_const).mul (continuousOn_id.add continuousOn_const)
  · intro x hx
    have hx0 : 0 ≤ x := hx
    have hi : (0 : ℝ) < idx i := by exact_mod_cast idx_pos i
    have hj : (0 : ℝ) < idx j := by exact_mod_cast idx_pos j
    exact mul_ne_zero (add_pos_of_nonneg_of_pos hx0 hi).ne' (add_pos_of_nonneg_of_pos hx0 hj).ne'

lemma ratFun_decay_bound {N : ℕ} (M : MatrixData N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → |ratFun M x| ≤ C / (1 + x) ^ 3 := by
  set C₁ : ℝ := ∑ i : Fin N, ∑ j : Fin N, |(M.c i j : ℝ)|
  set C₂ : ℝ := (∑ i : Fin N, |(poleCoeff M i : ℝ)| * (idx i : ℝ) ^ 2) +
    (∑ i : Fin N, |(diag M i : ℝ)| * (2 * (idx i : ℝ) + (idx i : ℝ) ^ 2))
  refine ⟨max (8 * C₁) (8 * C₂), by positivity, fun x hx => ?_⟩
  by_cases hx1 : x ≤ 1
  · have h1 : |ratFun M x| ≤ C₁ := by
      unfold ratFun
      calc |∑ i : Fin N, ∑ j : Fin N, (M.c i j : ℝ) / ((x + idx i) * (x + idx j))|
          ≤ ∑ i : Fin N, |∑ j : Fin N, (M.c i j : ℝ) / ((x + idx i) * (x + idx j))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin N, ∑ j : Fin N, |(M.c i j : ℝ) / ((x + idx i) * (x + idx j))| :=
            Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ C₁ := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have hi : (1 : ℝ) ≤ x + idx i := by
              have : (1 : ℝ) ≤ idx i := by exact_mod_cast idx_pos i
              linarith
            have hj : (1 : ℝ) ≤ x + idx j := by
              have : (1 : ℝ) ≤ idx j := by exact_mod_cast idx_pos j
              linarith
            rw [abs_div, abs_of_pos (mul_pos (lt_of_lt_of_le zero_lt_one hi) (lt_of_lt_of_le zero_lt_one hj))]
            exact div_le_self (abs_nonneg _) (by nlinarith)
    have h2 : (1 + x) ^ 3 ≤ 8 := by nlinarith [sq_nonneg x, hx]
    have h1x : 0 < (1 + x) ^ 3 := by positivity
    have hC1 : 0 ≤ C₁ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h3 : C₁ ≤ 8 * C₁ / (1 + x) ^ 3 := (le_div_iff₀ h1x).mpr (by nlinarith)
    exact h1.trans (h3.trans (div_le_div_of_nonneg_right (le_max_left _ _) h1x.le))
  · push Not at hx1
    have hxpos : 0 < x := by linarith
    have hpf := ratFun_eq_partial_fractions M hxpos
    have he0 : ∑ i : Fin N, (poleCoeff M i : ℝ) = 0 := by exact_mod_cast sum_poleCoeff M
    have he1 : ∑ i : Fin N, (poleCoeff M i : ℝ) * (idx i : ℝ) = (mass M : ℝ) := by
      exact_mod_cast sum_mul_poleCoeff M
    have hrew : ratFun M x =
        (∑ i : Fin N, (poleCoeff M i : ℝ) * ((idx i : ℝ) ^ 2 / (x ^ 2 * (x + idx i)))) -
        (∑ i : Fin N, (diag M i : ℝ) * ((2 * (idx i : ℝ) * x + (idx i : ℝ) ^ 2) / (x ^ 2 * (x + idx i) ^ 2))) := by
      rw [hpf]
      have hzero :
          (∑ i : Fin N, (poleCoeff M i : ℝ) / x) -
          (∑ i : Fin N, (poleCoeff M i : ℝ) * (idx i : ℝ) / x ^ 2) +
          (∑ i : Fin N, (diag M i : ℝ) / x ^ 2) = 0 := by
        rw [← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div, he0, he1]
        have hm : (∑ i : Fin N, (diag M i : ℝ)) = (mass M : ℝ) := by
          unfold mass; exact_mod_cast rfl
        rw [hm]; ring
      have hsplit :
          ∑ i : Fin N, ((poleCoeff M i : ℝ) / (x + idx i) + (diag M i : ℝ) / (x + idx i) ^ 2) =
          ((∑ i : Fin N, (poleCoeff M i : ℝ) / x) -
            (∑ i : Fin N, (poleCoeff M i : ℝ) * (idx i : ℝ) / x ^ 2) +
            (∑ i : Fin N, (diag M i : ℝ) / x ^ 2)) +
          ((∑ i : Fin N, (poleCoeff M i : ℝ) * ((idx i : ℝ) ^ 2 / (x ^ 2 * (x + idx i)))) -
            (∑ i : Fin N, (diag M i : ℝ) * ((2 * (idx i : ℝ) * x + (idx i : ℝ) ^ 2) / (x ^ 2 * (x + idx i) ^ 2)))) := by
        simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : 0 < x + idx i := by
          have : (0 : ℝ) < idx i := by exact_mod_cast idx_pos i
          linarith
        field_simp [hxpos.ne', hi.ne']; ring
      linarith
    have hbd : |ratFun M x| ≤ C₂ / x ^ 3 := by
      rw [hrew]
      calc |_ - _| ≤ |∑ i : Fin N, (poleCoeff M i : ℝ) * ((idx i : ℝ) ^ 2 / (x ^ 2 * (x + idx i)))| +
              |∑ i : Fin N, (diag M i : ℝ) * ((2 * (idx i : ℝ) * x + (idx i : ℝ) ^ 2) / (x ^ 2 * (x + idx i) ^ 2))| :=
            abs_sub _ _
        _ ≤ (∑ i : Fin N, |(poleCoeff M i : ℝ)| * ((idx i : ℝ) ^ 2 / x ^ 3)) +
            (∑ i : Fin N, |(diag M i : ℝ)| * ((2 * (idx i : ℝ) + (idx i : ℝ) ^ 2) / x ^ 3)) := by
            refine add_le_add ?_ ?_
            · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
              have hi : (0 : ℝ) < idx i := by exact_mod_cast idx_pos i
              rw [abs_mul, abs_of_nonneg (show 0 ≤ (idx i : ℝ) ^ 2 / (x ^ 2 * (x + idx i)) by positivity)]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hxpos 3) (by nlinarith)
            · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
              have hi : (0 : ℝ) < idx i := by exact_mod_cast idx_pos i
              rw [abs_mul, abs_of_nonneg (show 0 ≤ (2 * (idx i : ℝ) * x + (idx i : ℝ) ^ 2) / (x ^ 2 * (x + idx i) ^ 2) by positivity)]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hnum : 2 * (idx i : ℝ) * x + (idx i : ℝ) ^ 2 ≤ (2 * (idx i : ℝ) + (idx i : ℝ) ^ 2) * x := by
                nlinarith
              have hden : x ^ 4 ≤ x ^ 2 * (x + idx i) ^ 2 := by
                have hsq : x ^ 2 ≤ (x + idx i) ^ 2 := by nlinarith
                nlinarith [sq_nonneg x]
              calc (2 * (idx i : ℝ) * x + (idx i : ℝ) ^ 2) / (x ^ 2 * (x + idx i) ^ 2)
                  ≤ ((2 * (idx i : ℝ) + (idx i : ℝ) ^ 2) * x) / x ^ 4 :=
                    div_le_div₀ (by positivity) hnum (by positivity) hden
                _ = (2 * (idx i : ℝ) + (idx i : ℝ) ^ 2) / x ^ 3 := by field_simp [hxpos.ne']
        _ = C₂ / x ^ 3 := by
            unfold C₂; rw [add_div, Finset.sum_div, Finset.sum_div]
            congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
    have h8 : (1 + x) ^ 3 ≤ 8 * x ^ 3 := by
      have := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + x) (by linarith : 1 + x ≤ 2 * x) 3
      calc (1 + x) ^ 3 ≤ (2 * x) ^ 3 := this
        _ = 8 * x ^ 3 := by ring
    have hC2 : 0 ≤ C₂ := add_nonneg
      (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (by positivity))
    have hdiv : C₂ / x ^ 3 ≤ 8 * C₂ / (1 + x) ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact hbd.trans (hdiv.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))

lemma integrableOn_absMellin {N h : ℕ} (M : MatrixData N) (hh : 1 ≤ h) :
    IntegrableOn (fun x : ℝ => (1 + (⌊x / (h : ℝ)⌋ : ℝ)) * |ratFun M x|) (Set.Ioi 0) volume := by
  rcases ratFun_decay_bound M with ⟨C, hC, hdec⟩
  have hdom : IntegrableOn (fun x : ℝ => C * (1 + x) ^ (-(2 : ℝ))) (Set.Ioi 0) volume := by
    have h2 : IntegrableOn (fun x : ℝ => (1 + x) ^ (-(2 : ℝ))) (Set.Ioi 0) volume := by
      have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ici 0 := Set.Ioi_subset_Ici_self
      have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (fun t : ℝ => -(1 + t)⁻¹) ((1 + x) ^ (-(2 : ℝ))) x := by
        intro x hx
        have hx0 : 0 ≤ x := hx
        have hp : (0 : ℝ) < 1 + x := by linarith
        have hd : HasDerivAt (fun t : ℝ => -(1 + t)⁻¹) ((1 + x) ^ 2)⁻¹ x := by
          have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
            simpa using (hasDerivAt_id x).const_add (1 : ℝ)
          convert (h1.inv hp.ne').neg using 1; ring
        have heq : ((1 + x) ^ 2)⁻¹ = (1 + x) ^ (-(2 : ℝ)) := by
          rw [Real.rpow_neg hp.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rwa [heq] at hd
      have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ (1 + x) ^ (-(2 : ℝ)) := fun x hx =>
        Real.rpow_nonneg (by linarith [show (0 : ℝ) < x from hx]) _
      have htend : Filter.Tendsto (fun t : ℝ => -(1 + t)⁻¹) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun t : ℝ => (1 + t)) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_left _ 1 Filter.tendsto_id
        simpa using (tendsto_inv_atTop_zero.comp h1).neg
      exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend
    exact h2.const_mul C
  refine hdom.mono' ?_ ?_
  · have hmeas_fl : Measurable (fun x : ℝ => (1 + (⌊x / (h : ℝ)⌋ : ℝ))) :=
      measurable_const.add ((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp
        (Int.measurable_floor.comp (measurable_id.div_const _)))
    have hmeas_R : AEStronglyMeasurable (fun x : ℝ => |ratFun M x|) (volume.restrict (Set.Ioi 0)) :=
      ((ratFun_continuousOn M).mono Set.Ioi_subset_Ici_self).abs.aestronglyMeasurable measurableSet_Ioi
    exact hmeas_fl.aestronglyMeasurable.mul hmeas_R
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    have hfl_nn : 0 ≤ (⌊x / (h : ℝ)⌋ : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr (by positivity : (0 : ℝ) ≤ x / h)
    have hfl_le : (⌊x / (h : ℝ)⌋ : ℝ) ≤ x := by
      have h1 : (⌊x / (h : ℝ)⌋ : ℝ) ≤ x / (h : ℝ) := Int.floor_le _
      have h2 : x / (h : ℝ) ≤ x := div_le_self hx0.le (by exact_mod_cast hh)
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (abs_nonneg _))]
    calc (1 + (⌊x / (h : ℝ)⌋ : ℝ)) * |ratFun M x|
        ≤ (1 + x) * (C / (1 + x) ^ 3) :=
          mul_le_mul (by linarith) (hdec x hx0.le) (abs_nonneg _) (by linarith)
      _ = C * (1 + x) ^ (-(2 : ℝ)) := by
          have hp : (0 : ℝ) < 1 + x := by linarith
          rw [Real.rpow_neg hp.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp [hp.ne']

lemma abs_signedMellin_eq_absMellin {N h : ℕ} (M : MatrixData N) (hh : 1 ≤ h)
    (hsign : (∀ x : ℝ, 0 < x → 0 ≤ ratFun M x) ∨ (∀ x : ℝ, 0 < x → ratFun M x ≤ 0)) :
    |signedMellin M h| = absMellin M h := by
  unfold signedMellin absMellin
  rcases hsign with hpos | hneg
  · have heq : ∫ x in Set.Ioi (0 : ℝ), (1 + (⌊x / (h : ℝ)⌋ : ℝ)) * |ratFun M x| =
        ∫ x in Set.Ioi (0 : ℝ), (1 + (⌊x / (h : ℝ)⌋ : ℝ)) * ratFun M x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [abs_of_nonneg (hpos x hx)]
    rw [heq, abs_of_nonneg]
    refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
    have hfl : 0 ≤ (⌊x / (h : ℝ)⌋ : ℝ) := by
      have : (0 : ℤ) ≤ ⌊x / (h : ℝ)⌋ := Int.floor_nonneg.mpr (div_nonneg hx.le (Nat.cast_nonneg h))
      exact_mod_cast this
    exact mul_nonneg (by linarith) (hpos x hx)
  · have heq : ∫ x in Set.Ioi (0 : ℝ), (1 + (⌊x / (h : ℝ)⌋ : ℝ)) * |ratFun M x| =
        -(∫ x in Set.Ioi (0 : ℝ), (1 + (⌊x / (h : ℝ)⌋ : ℝ)) * ratFun M x) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [abs_of_nonpos (hneg x hx)]; ring
    rw [heq, abs_of_nonpos]
    refine setIntegral_nonpos measurableSet_Ioi fun x hx => ?_
    have hfl : 0 ≤ (⌊x / (h : ℝ)⌋ : ℝ) := by
      have : (0 : ℤ) ≤ ⌊x / (h : ℝ)⌋ := Int.floor_nonneg.mpr (div_nonneg hx.le (Nat.cast_nonneg h))
      exact_mod_cast this
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (hneg x hx)

/-! ### Part 3: Lemma 5.1 (Absolute Mellin lower bounds) -/

/-- The numerator polynomial `V(z) = R(Nz) ∏_{j=1}^N (Nz + j)²` of degree `≤ 2N`. -/
noncomputable def numPolyN {N : ℕ} (M : MatrixData N) : Polynomial ℝ :=
  ∑ i : Fin N, ∑ j : Fin N,
    Polynomial.C (M.c i j : ℝ) *
      (∏ l ∈ univ.erase i, (Polynomial.C (N : ℝ) * Polynomial.X + Polynomial.C (idx l : ℝ))) *
      (∏ l ∈ univ.erase j, (Polynomial.C (N : ℝ) * Polynomial.X + Polynomial.C (idx l : ℝ)))

lemma numPolyN_natDegree_le {N : ℕ} (M : MatrixData N) : (numPolyN M).natDegree ≤ 2 * N := by
  unfold numPolyN
  have hpd : ∀ i : Fin N,
      (∏ l ∈ univ.erase i, (Polynomial.C (N : ℝ) * Polynomial.X + Polynomial.C (idx l : ℝ))).natDegree ≤ N := fun i => by
    calc _ ≤ ∑ l ∈ univ.erase i, (Polynomial.C (N : ℝ) * Polynomial.X + Polynomial.C (idx l : ℝ)).natDegree :=
            Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _l ∈ univ.erase i, 1 := Finset.sum_le_sum
            (f := fun l => (Polynomial.C (N : ℝ) * Polynomial.X + Polynomial.C (idx l : ℝ)).natDegree)
            fun _ _ => (Polynomial.natDegree_add_le _ _).trans
              (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
      _ ≤ N := by simp [card_erase_of_mem (mem_univ i)]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
  calc _ ≤ (Polynomial.C (M.c i j : ℝ) *
          ∏ l ∈ univ.erase i, (Polynomial.C (N : ℝ) * Polynomial.X + Polynomial.C (idx l : ℝ))).natDegree +
        (∏ l ∈ univ.erase j, (Polynomial.C (N : ℝ) * Polynomial.X + Polynomial.C (idx l : ℝ))).natDegree :=
          Polynomial.natDegree_mul_le
    _ ≤ N + N := Nat.add_le_add ((Polynomial.natDegree_C_mul_le _ _).trans (hpd i)) (hpd j)
    _ = 2 * N := by ring

lemma numPolyN_eval_pos {N : ℕ} (M : MatrixData N) {z : ℝ} (hz : 0 < z) :
    (numPolyN M).eval z = ratFun M (N * z) * ∏ l : Fin N, ((N : ℝ) * z + idx l) ^ 2 := by
  unfold numPolyN ratFun
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp only [map_sum, map_mul, map_prod, map_add, Polynomial.coe_evalRingHom,
    Polynomial.eval_C, Polynomial.eval_X, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hfi : (∏ l ∈ univ.erase i, ((N : ℝ) * z + idx l)) * ((N : ℝ) * z + idx i) =
      ∏ l : Fin N, ((N : ℝ) * z + idx l) := by
    rw [mul_comm]; exact Finset.mul_prod_erase univ _ (mem_univ i)
  have hfj : (∏ l ∈ univ.erase j, ((N : ℝ) * z + idx l)) * ((N : ℝ) * z + idx j) =
      ∏ l : Fin N, ((N : ℝ) * z + idx l) := by
    rw [mul_comm]; exact Finset.mul_prod_erase univ _ (mem_univ j)
  have hi : 0 < (N : ℝ) * z + idx i := by
    have : (0 : ℝ) < idx i := by exact_mod_cast idx_pos i
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  have hj : 0 < (N : ℝ) * z + idx j := by
    have : (0 : ℝ) < idx j := by exact_mod_cast idx_pos j
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  rw [Finset.prod_pow, sq]
  have h1 : (∏ l ∈ univ.erase i, ((N : ℝ) * z + idx l)) * ((N : ℝ) * z + idx i) =
      (∏ l ∈ univ.erase j, ((N : ℝ) * z + idx l)) * ((N : ℝ) * z + idx j) := hfi.trans hfj.symm
  rw [← hfi]
  conv_rhs => rw [mul_assoc, h1]
  field_simp [hi.ne', hj.ne']

/-- **Lemma 5.1(1)**: `|Q| ≤ exp(18 * N) * M_h` for all `N ≥ 2`, `1 ≤ h ≤ N`. -/
theorem abs_mass_le_exp_mul_mellin {N h : ℕ} (M : MatrixData N) (hN : 2 ≤ N) (hh : 1 ≤ h) :
    |(mass M : ℝ)| ≤ Real.exp (18 * N) * absMellin M h := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hI : ∫ z in (0 : ℝ)..1, |(numPolyN M).eval z| ≤
      (2 * (N : ℝ)) ^ (2 * N) / N * absMellin M h := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun x : ℝ => |(numPolyN M).eval (x / N)|) (a := (0 : ℝ)) (b := 1) hNpos.ne'
    have h1 : ∫ z in (0 : ℝ)..1, |(numPolyN M).eval z| =
        (N : ℝ)⁻¹ * ∫ x in (0 : ℝ)..N, |ratFun M x| * ∏ l : Fin N, (x + idx l) ^ 2 := by
      have heq1 : ∫ z in (0 : ℝ)..1, |(numPolyN M).eval z| =
          (N : ℝ)⁻¹ * ∫ x in (0 : ℝ)..N, |(numPolyN M).eval (x / N)| := by
        have := intervalIntegral.integral_comp_mul_left
          (f := fun x : ℝ => |(numPolyN M).eval (x / N)|) (a := (0 : ℝ)) (b := 1) hNpos.ne'
        simp only [mul_zero, mul_one, mul_div_cancel_left₀ _ hNpos.ne', smul_eq_mul] at this
        exact this
      rw [heq1]; congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬ x ≠ 0} = 0)] with x hx0 hxmem
      rw [Set.uIoc_of_le hNpos.le] at hxmem
      have hxp : 0 < x := hxmem.1
      have hpn : 0 ≤ ∏ l : Fin N, (x + idx l) ^ 2 := Finset.prod_nonneg fun _ _ => sq_nonneg _
      rw [numPolyN_eval_pos M (div_pos hxp hNpos), mul_div_cancel₀ _ hNpos.ne',
        mul_comm, abs_mul, abs_of_nonneg hpn, mul_comm]
    rw [h1, div_eq_mul_inv, mul_comm ((2 * (N : ℝ)) ^ (2 * N)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
    have hle1 : ∫ x in (0 : ℝ)..N, |ratFun M x| * ∏ l : Fin N, (x + idx l) ^ 2 ≤
        (2 * (N : ℝ)) ^ (2 * N) * ∫ x in (0 : ℝ)..N, |ratFun M x| := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hNpos.le ?_ ?_ fun x hx => ?_
      · exact ((ratFun_continuousOn M).mono (Set.Icc_subset_Ici_self)).abs.mul
          (Continuous.continuousOn (by fun_prop)) |>.intervalIntegrable_of_Icc hNpos.le
      · exact (((ratFun_continuousOn M).mono Set.Icc_subset_Ici_self).abs.const_mul _).intervalIntegrable_of_Icc hNpos.le
      · rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        calc ∏ l : Fin N, (x + idx l) ^ 2
            ≤ ∏ _l : Fin N, (2 * (N : ℝ)) ^ 2 := by
              gcongr with l _
              · have : (0 : ℝ) ≤ idx l := Nat.cast_nonneg _
                linarith [hx.1]
              · have hl : (idx l : ℝ) ≤ N := by exact_mod_cast idx_le l
                linarith [hx.2]
          _ = (2 * (N : ℝ)) ^ (2 * N) := by
              rw [Finset.prod_const, Finset.card_fin, ← pow_mul]
    have hle2 : ∫ x in (0 : ℝ)..N, |ratFun M x| ≤ absMellin M h := by
      rw [intervalIntegral.integral_of_le hNpos.le]
      unfold absMellin
      calc ∫ x in Set.Ioc (0 : ℝ) (N : ℝ), |ratFun M x|
          ≤ ∫ x in Set.Ioc (0 : ℝ) (N : ℝ), (1 + (⌊x / (h : ℝ)⌋ : ℝ)) * |ratFun M x| := by
              refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun x hx => ?_
              · exact (((ratFun_continuousOn M).mono Set.Icc_subset_Ici_self).abs.integrableOn_Icc).mono_set
                  Set.Ioc_subset_Icc_self
              · exact (integrableOn_absMellin M hh).mono_set Set.Ioc_subset_Ioi_self
              · have hfl : 0 ≤ (⌊x / (h : ℝ)⌋ : ℝ) := by
                  have : (0 : ℤ) ≤ ⌊x / (h : ℝ)⌋ := Int.floor_nonneg.mpr (div_nonneg hx.1.le (Nat.cast_nonneg h))
                  exact_mod_cast this
                nlinarith [abs_nonneg (ratFun M x)]
        _ ≤ ∫ x in Set.Ioi (0 : ℝ), (1 + (⌊x / (h : ℝ)⌋ : ℝ)) * |ratFun M x| :=
              setIntegral_mono_set (integrableOn_absMellin M hh)
                (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
                    have hfl : 0 ≤ (⌊x / (h : ℝ)⌋ : ℝ) := by
                      have : (0 : ℤ) ≤ ⌊x / (h : ℝ)⌋ := Int.floor_nonneg.mpr (div_nonneg hx.le (Nat.cast_nonneg h))
                      exact_mod_cast this
                    exact mul_nonneg (by linarith) (abs_nonneg _))
                (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
    exact hle1.trans (mul_le_mul_of_nonneg_left hle2 (by positivity))
  -- Pointwise bound at `z = -idx i / N`
  have hdi_bd : ∀ i : Fin N,
      |(diag M i : ℝ)| * (∏ l ∈ univ.erase i, ((idx l : ℝ) - (idx i : ℝ)) ^ 2) ≤
      (2 * N + 1 : ℝ) ^ 2 * 8 ^ (2 * N) * ((2 * (N : ℝ)) ^ (2 * N) / N * absMellin M h) := by
    intro i
    have hval : (numPolyN M).eval (-(idx i : ℝ) / N) =
        (diag M i : ℝ) * ∏ l ∈ univ.erase i, ((idx l : ℝ) - (idx i : ℝ)) ^ 2 := by
      unfold numPolyN
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [map_sum, map_mul, map_prod, map_add, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · rw [Finset.prod_pow]; simp only [diag]
          have : ∀ l : Fin N, (N : ℝ) * (-(idx i : ℝ) / N) + idx l = (idx l : ℝ) - (idx i : ℝ) := fun l => by
            field_simp [hNpos.ne']; ring
          simp_rw [this]; ring
        · intro j _ hji
          have hp0 : ∏ l ∈ univ.erase j, ((N : ℝ) * (-(idx i : ℝ) / N) + idx l) = 0 :=
            Finset.prod_eq_zero (mem_erase.mpr ⟨hji.symm, mem_univ i⟩) (by field_simp [hNpos.ne']; ring)
          rw [hp0, mul_zero]
        · intro hnot; exact absurd (mem_univ i) hnot
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j _ => ?_
        have hp0 : ∏ l ∈ univ.erase i', ((N : ℝ) * (-(idx i : ℝ) / N) + idx l) = 0 :=
          Finset.prod_eq_zero (mem_erase.mpr ⟨hi'.symm, mem_univ i⟩) (by field_simp [hNpos.ne']; ring)
        rw [hp0, mul_zero, zero_mul]
      · intro hnot; exact absurd (mem_univ i) hnot
    have hleg := eval_bound_legendre_one (numPolyN M) (numPolyN_natDegree_le M)
      (z := -(idx i : ℝ) / N) (by
        rw [abs_div, abs_neg, abs_of_pos (by exact_mod_cast idx_pos i), abs_of_pos hNpos]
        exact (div_le_one hNpos).mpr (by exact_mod_cast idx_le i))
    have hpn : 0 ≤ ∏ l ∈ univ.erase i, ((idx l : ℝ) - (idx i : ℝ)) ^ 2 :=
      Finset.prod_nonneg fun _ _ => sq_nonneg _
    rw [hval, mul_comm, abs_mul, abs_of_nonneg hpn, mul_comm] at hleg
    have hleg' : |(diag M i : ℝ)| * ∏ l ∈ univ.erase i, ((idx l : ℝ) - (idx i : ℝ)) ^ 2 ≤
        ((2 * N + 1 : ℝ) ^ 2 * 8 ^ (2 * N)) * ∫ x in (0 : ℝ)..1, |(numPolyN M).eval x| := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hleg
    exact hleg'.trans (mul_le_mul_of_nonneg_left hI (by positivity))
  -- Lower bound `∏_{l ≠ i} (l - i)² = ((i-1)! (N-i)!)² ≥ ((N-1)!/2^(N-1))²`
  have hfact_prod : ∀ m : ℕ, m.factorial = ∏ k ∈ Icc 1 m, k := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Nat.factorial_succ, Finset.prod_Icc_succ_top (by omega), ih, mul_comm]
  have hprod_lb : ∀ i : Fin N,
      ((N - 1).factorial : ℝ) ^ 2 / (4 : ℝ) ^ (N - 1) ≤
      ∏ l ∈ univ.erase i, ((idx l : ℝ) - (idx i : ℝ)) ^ 2 := by
    intro i
    have hfact_eq : ∏ l ∈ univ.erase i, ((idx l : ℝ) - (idx i : ℝ)) ^ 2 =
        ((i.val.factorial : ℝ) * ((N - 1 - i.val).factorial : ℝ)) ^ 2 := by
      have hsplit : univ.erase i = (univ.filter (fun l : Fin N => l.val < i.val)) ∪
          (univ.filter (fun l : Fin N => i.val < l.val)) := by
        ext l; simp only [mem_erase, mem_univ, and_true, mem_union, mem_filter, true_and]
        exact ⟨fun h => lt_or_gt_of_ne (fun he => h (Fin.ext he)),
          fun h he => by subst he; omega⟩
      have hdisj : Disjoint (univ.filter (fun l : Fin N => l.val < i.val))
          (univ.filter (fun l : Fin N => i.val < l.val)) := by
        rw [Finset.disjoint_left]; intro l h1 h2
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hL : ∏ l ∈ univ.filter (fun l : Fin N => l.val < i.val), ((idx l : ℝ) - (idx i : ℝ)) ^ 2 =
          (i.val.factorial : ℝ) ^ 2 := by
        have h1 : ∏ l ∈ univ.filter (fun l : Fin N => l.val < i.val), |(idx l : ℝ) - (idx i : ℝ)| =
            (i.val.factorial : ℝ) := by
          rw [show (i.val.factorial : ℝ) = ∏ k ∈ Icc 1 i.val, (k : ℝ) by
            rw [← Nat.cast_prod, ← hfact_prod]]
          refine Finset.prod_bij (fun l _ => i.val - l.val) ?_ ?_ ?_ ?_
          · intro l hl; have := (mem_filter.mp hl).2; exact mem_Icc.mpr ⟨by omega, by omega⟩
          · intro l₁ hl₁ l₂ hl₂ heq
            have h1 := (mem_filter.mp hl₁).2; have h2 := (mem_filter.mp hl₂).2
            exact Fin.ext (by omega)
          · intro k hk; rw [mem_Icc] at hk
            refine ⟨⟨i.val - k, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
          · intro l hl; have h1 := (mem_filter.mp hl).2
            unfold idx; push_cast
            have : (l.val : ℝ) + 1 - ((i.val : ℝ) + 1) = -((i.val - l.val : ℕ) : ℝ) := by
              rw [Nat.cast_sub h1.le]; ring
            rw [this, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
        calc ∏ l ∈ univ.filter (fun l : Fin N => l.val < i.val), ((idx l : ℝ) - (idx i : ℝ)) ^ 2
            = ∏ l ∈ univ.filter (fun l : Fin N => l.val < i.val), |(idx l : ℝ) - (idx i : ℝ)| ^ 2 :=
                Finset.prod_congr rfl fun _ _ => (sq_abs _).symm
          _ = (∏ l ∈ univ.filter (fun l : Fin N => l.val < i.val), |(idx l : ℝ) - (idx i : ℝ)|) ^ 2 :=
                Finset.prod_pow _ _ _
          _ = _ := by rw [h1]
      have hR : ∏ l ∈ univ.filter (fun l : Fin N => i.val < l.val), ((idx l : ℝ) - (idx i : ℝ)) ^ 2 =
          ((N - 1 - i.val).factorial : ℝ) ^ 2 := by
        have h1 : ∏ l ∈ univ.filter (fun l : Fin N => i.val < l.val), |(idx l : ℝ) - (idx i : ℝ)| =
            ((N - 1 - i.val).factorial : ℝ) := by
          rw [show ((N - 1 - i.val).factorial : ℝ) = ∏ k ∈ Icc 1 (N - 1 - i.val), (k : ℝ) by
            rw [← Nat.cast_prod, ← hfact_prod]]
          refine Finset.prod_bij (fun l _ => l.val - i.val) ?_ ?_ ?_ ?_
          · intro l hl; have := (mem_filter.mp hl).2; exact mem_Icc.mpr ⟨by omega, by omega⟩
          · intro l₁ hl₁ l₂ hl₂ heq
            have h1 := (mem_filter.mp hl₁).2; have h2 := (mem_filter.mp hl₂).2
            exact Fin.ext (by omega)
          · intro k hk; rw [mem_Icc] at hk
            refine ⟨⟨i.val + k, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
          · intro l hl; have h1 := (mem_filter.mp hl).2
            unfold idx; push_cast
            have : (l.val : ℝ) + 1 - ((i.val : ℝ) + 1) = ((l.val - i.val : ℕ) : ℝ) := by
              rw [Nat.cast_sub h1.le]; ring
            rw [this, abs_of_nonneg (Nat.cast_nonneg _)]
        calc ∏ l ∈ univ.filter (fun l : Fin N => i.val < l.val), ((idx l : ℝ) - (idx i : ℝ)) ^ 2
            = ∏ l ∈ univ.filter (fun l : Fin N => i.val < l.val), |(idx l : ℝ) - (idx i : ℝ)| ^ 2 :=
                Finset.prod_congr rfl fun _ _ => (sq_abs _).symm
          _ = (∏ l ∈ univ.filter (fun l : Fin N => i.val < l.val), |(idx l : ℝ) - (idx i : ℝ)|) ^ 2 :=
                Finset.prod_pow _ _ _
          _ = _ := by rw [h1]
      rw [hsplit, Finset.prod_union hdisj, hL, hR, mul_pow]
    rw [hfact_eq]
    have hbinom : (N - 1).factorial = i.val.factorial * (N - 1 - i.val).factorial * (N - 1).choose i.val := by
      have := Nat.choose_mul_factorial_mul_factorial (show i.val ≤ N - 1 by omega)
      linarith
    have hch : (N - 1).choose i.val ≤ 2 ^ (N - 1) := Nat.choose_le_two_pow _ _
    have hle : (N - 1).factorial ≤ i.val.factorial * (N - 1 - i.val).factorial * 2 ^ (N - 1) := by
      rw [hbinom]; exact Nat.mul_le_mul_left _ hch
    have hler : ((N - 1).factorial : ℝ) ≤
        ((i.val.factorial : ℝ) * ((N - 1 - i.val).factorial : ℝ)) * (2 : ℝ) ^ (N - 1) := by
      exact_mod_cast hle
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hler 2
    rw [mul_pow, ← pow_mul, mul_comm (N - 1) 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
    exact (div_le_iff₀ (by positivity)).mpr hsq
  -- Sum `|d_i|` over `i : Fin N` and bound the constant by `exp(12 * N)`
  have hQ_sum : |(mass M : ℝ)| ≤ ∑ i : Fin N, |(diag M i : ℝ)| := by
    unfold mass; rw [Int.cast_sum]; exact Finset.abs_sum_le_sum_abs _ _
  have hM_nn : 0 ≤ absMellin M h := by
    unfold absMellin
    refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
    have hfl : 0 ≤ (⌊x / (h : ℝ)⌋ : ℝ) := by
      have : (0 : ℤ) ≤ ⌊x / (h : ℝ)⌋ := Int.floor_nonneg.mpr (div_nonneg hx.le (Nat.cast_nonneg h))
      exact_mod_cast this
    exact mul_nonneg (by linarith) (abs_nonneg _)
  have hterm : ∀ i : Fin N, |(diag M i : ℝ)| ≤
      (4 : ℝ) ^ (N - 1) / ((N - 1).factorial : ℝ) ^ 2 *
      ((2 * N + 1 : ℝ) ^ 2 * 8 ^ (2 * N) * ((2 * (N : ℝ)) ^ (2 * N) / N * absMellin M h)) := by
    intro i
    have h1 := hdi_bd i
    have h2 := mul_le_mul_of_nonneg_left (hprod_lb i) (abs_nonneg (diag M i : ℝ))
    have h3 : |(diag M i : ℝ)| * (((N - 1).factorial : ℝ) ^ 2 / (4 : ℝ) ^ (N - 1)) ≤
        (2 * N + 1 : ℝ) ^ 2 * 8 ^ (2 * N) * ((2 * (N : ℝ)) ^ (2 * N) / N * absMellin M h) :=
      h2.trans h1
    have hfp : (0 : ℝ) < ((N - 1).factorial : ℝ) ^ 2 := by positivity
    have h4p : (0 : ℝ) < (4 : ℝ) ^ (N - 1) := by positivity
    have h3' := mul_le_mul_of_nonneg_right h3 h4p.le
    rw [mul_assoc, div_mul_cancel₀ _ h4p.ne'] at h3'
    calc |(diag M i : ℝ)|
        = (|(diag M i : ℝ)| * ((N - 1).factorial : ℝ) ^ 2) / ((N - 1).factorial : ℝ) ^ 2 := by
            field_simp [hfp.ne']
      _ ≤ (((2 * N + 1 : ℝ) ^ 2 * 8 ^ (2 * N) * ((2 * (N : ℝ)) ^ (2 * N) / N * absMellin M h)) *
            (4 : ℝ) ^ (N - 1)) / ((N - 1).factorial : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right h3' hfp.le
      _ = _ := by ring
  have hsum_bd : |(mass M : ℝ)| ≤
      (2 * N + 1 : ℝ) ^ 2 * (4 : ℝ) ^ N * (8 : ℝ) ^ (2 * N) * (2 * (N : ℝ)) ^ (2 * N) /
        ((N - 1).factorial : ℝ) ^ 2 * absMellin M h := by
    calc |(mass M : ℝ)| ≤ ∑ i : Fin N, |(diag M i : ℝ)| := hQ_sum
      _ ≤ ∑ _i : Fin N, _ := Finset.sum_le_sum fun i _ => hterm i
      _ = (N : ℝ) * ((4 : ℝ) ^ (N - 1) / ((N - 1).factorial : ℝ) ^ 2 *
            ((2 * N + 1 : ℝ) ^ 2 * 8 ^ (2 * N) * ((2 * (N : ℝ)) ^ (2 * N) / N * absMellin M h))) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ _ := by
            have h4 : (4 : ℝ) ^ (N - 1) ≤ (4 : ℝ) ^ N :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have hpos : 0 ≤ (2 * N + 1 : ℝ) ^ 2 * 8 ^ (2 * N) * (2 * (N : ℝ)) ^ (2 * N) /
                ((N - 1).factorial : ℝ) ^ 2 * absMellin M h := by positivity
            calc _ = (4 : ℝ) ^ (N - 1) * ((2 * N + 1 : ℝ) ^ 2 * 8 ^ (2 * N) * (2 * (N : ℝ)) ^ (2 * N) /
                      ((N - 1).factorial : ℝ) ^ 2 * absMellin M h) := by
                    field_simp [hNpos.ne']
              _ ≤ (4 : ℝ) ^ N * ((2 * N + 1 : ℝ) ^ 2 * 8 ^ (2 * N) * (2 * (N : ℝ)) ^ (2 * N) /
                      ((N - 1).factorial : ℝ) ^ 2 * absMellin M h) :=
                    mul_le_mul_of_nonneg_right h4 hpos
              _ = _ := by ring
  refine hsum_bd.trans (mul_le_mul_of_nonneg_right ?_ hM_nn)
  -- Show `(2N+1)² * 4^N * 8^(2N) * (2N)^(2N) / ((N-1)!)² ≤ exp(12 * N)`
  have hfac : ((N : ℝ) / Real.exp 1) ^ N ≤ (N.factorial : ℝ) := by
    have hlog := log_factorial_ge N (by omega)
    have h1 : Real.log (((N : ℝ) / Real.exp 1) ^ N) ≤ Real.log (N.factorial : ℝ) := by
      rw [Real.log_pow, Real.log_div hNpos.ne' (Real.exp_pos 1).ne', Real.log_exp]; linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp h1
  have hfac_pred : ((N : ℝ) / Real.exp 1) ^ N / (N : ℝ) ≤ ((N - 1).factorial : ℝ) := by
    have heq : (N.factorial : ℝ) = (N : ℝ) * ((N - 1).factorial : ℝ) := by
      have := Nat.mul_factorial_pred (show N ≠ 0 by omega)
      exact_mod_cast this.symm
    rw [div_le_iff₀ hNpos, mul_comm]; exact hfac.trans_eq heq
  have hconst_le : (2 * N + 1 : ℝ) ^ 2 * (4 : ℝ) ^ N * (8 : ℝ) ^ (2 * N) *
      (2 * (N : ℝ)) ^ (2 * N) / ((N - 1).factorial : ℝ) ^ 2 ≤ Real.exp (18 * N) := by
    have h1 : (2 * N + 1 : ℝ) ^ 2 * (4 : ℝ) ^ N * (8 : ℝ) ^ (2 * N) *
        (2 * (N : ℝ)) ^ (2 * N) / ((N - 1).factorial : ℝ) ^ 2 ≤
        (N : ℝ) ^ 2 * (2 * N + 1 : ℝ) ^ 2 * (4 : ℝ) ^ N * (64 : ℝ) ^ N * (4 : ℝ) ^ N * Real.exp (2 * N) := by
      have hsq : ((N : ℝ) / Real.exp 1) ^ (2 * N) / (N : ℝ) ^ 2 ≤ ((N - 1).factorial : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hfac_pred 2
        rw [div_pow, ← pow_mul, mul_comm N 2] at this; exact this
      have hpos : (0 : ℝ) < ((N : ℝ) / Real.exp 1) ^ (2 * N) / (N : ℝ) ^ 2 := by positivity
      calc _ ≤ (2 * N + 1 : ℝ) ^ 2 * (4 : ℝ) ^ N * (8 : ℝ) ^ (2 * N) *
              (2 * (N : ℝ)) ^ (2 * N) / (((N : ℝ) / Real.exp 1) ^ (2 * N) / (N : ℝ) ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) hpos hsq
        _ = (N : ℝ) ^ 2 * (2 * N + 1 : ℝ) ^ 2 * (4 : ℝ) ^ N * (64 : ℝ) ^ N * (4 : ℝ) ^ N * Real.exp (2 * N) := by
              rw [show (8 : ℝ) ^ (2 * N) = (64 : ℝ) ^ N by rw [pow_mul]; norm_num,
                  show (2 * (N : ℝ)) ^ (2 * N) = (4 : ℝ) ^ N * (N : ℝ) ^ (2 * N) by
                    rw [mul_pow, pow_mul (2 : ℝ), show (2 : ℝ) ^ 2 = 4 by norm_num],
                  div_pow]
              have hexp : (Real.exp 1) ^ (2 * N) = Real.exp (2 * N) := by
                rw [← Real.exp_natCast_mul]; push_cast; ring_nf
              rw [hexp]
              field_simp [hNpos.ne', (Real.exp_pos (2 * N)).ne', (pow_pos hNpos (2 * N)).ne']
    refine h1.trans ?_
    have hlog_lhs : Real.log ((N : ℝ) ^ 2 * (2 * N + 1 : ℝ) ^ 2 * (4 : ℝ) ^ N *
        (64 : ℝ) ^ N * (4 : ℝ) ^ N * Real.exp (2 * N)) ≤ 18 * N := by
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp]
      push_cast
      have hlogN : Real.log (N : ℝ) ≤ (N : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hNpos]
      have hlog2N1 : Real.log (2 * N + 1 : ℝ) ≤ 2 * (N : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * N + 1 by positivity)]
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        push_cast; linarith
      have hlog64 : Real.log 64 = 3 * Real.log 4 := by
        rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
      rw [hlog64]
      nlinarith
    exact (Real.log_le_iff_le_exp (by positivity)).mp hlog_lhs
  exact hconst_le

/-! ### Part 4: Lemma 5.1(2)–(3) (Mellin lower bound via `δ` and `k`) -/

/-- Elementary binomial upper bound: `C(a, b) ≤ (e * a / b)^b` for `1 ≤ b ≤ a`. -/
lemma choose_le_exp_mul_div_pow {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    (a.choose b : ℝ) ≤ (Real.exp 1 * (a : ℝ) / (b : ℝ)) ^ b := by
  have hbp : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hap : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  set t : ℝ := (b : ℝ) / (a : ℝ)
  have ht : 0 < t := div_pos hbp hap
  have hterm : (a.choose b : ℝ) * t ^ b ≤ (t + 1) ^ a := by
    rw [add_pow]
    have hmem : b ∈ range (a + 1) := mem_range.mpr (by omega)
    calc (a.choose b : ℝ) * t ^ b
        = t ^ b * (1 : ℝ) ^ (a - b) * (a.choose b : ℝ) := by ring
      _ ≤ ∑ m ∈ range (a + 1), t ^ m * (1 : ℝ) ^ (a - m) * (a.choose m : ℝ) :=
          Finset.single_le_sum (f := fun m => t ^ m * (1 : ℝ) ^ (a - m) * (a.choose m : ℝ))
            (fun m _ => by positivity) hmem
  have h1t : (t + 1) ^ a ≤ Real.exp (b : ℝ) := by
    have hle : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    calc (t + 1) ^ a ≤ (Real.exp t) ^ a := pow_le_pow_left₀ (by linarith) hle a
      _ = Real.exp ((a : ℝ) * t) := (Real.exp_natCast_mul a t).symm
      _ = Real.exp (b : ℝ) := by simp only [t]; congr 1; field_simp [hap.ne']
  have hcomb : (a.choose b : ℝ) ≤ Real.exp (b : ℝ) / t ^ b :=
    (le_div_iff₀ (pow_pos ht b)).mpr (hterm.trans h1t)
  refine hcomb.trans_eq ?_
  have hexp : Real.exp (b : ℝ) = (Real.exp 1) ^ b := by
    rw [← Real.exp_natCast_mul b 1]; simp
  rw [hexp, ← div_pow]
  congr 1; simp only [t]; field_simp [hbp.ne', hap.ne']

/-- Evaluation of `invNumPoly M` at `z > 0`: `V₀(z) = z⁻² R(1/z) ∏ (1 + l z)²`. -/
lemma invNumPoly_eval_pos {N : ℕ} (M : MatrixData N) {z : ℝ} (hz : 0 < z) :
    ((invNumPoly M).map (algebraMap ℚ ℝ)).eval z =
      z⁻¹ ^ 2 * ratFun M z⁻¹ * ∏ l : Fin N, (1 + (idx l : ℝ) * z) ^ 2 := by
  unfold invNumPoly ratFun
  rw [Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom, map_sum]
  simp only [map_sum, map_mul, map_prod, map_add, map_one, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C, Polynomial.eval₂_X]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hfi : (∏ l ∈ univ.erase i, (1 + (idx l : ℝ) * z)) * (1 + (idx i : ℝ) * z) =
      ∏ l : Fin N, (1 + (idx l : ℝ) * z) := by
    rw [mul_comm]; exact Finset.mul_prod_erase univ _ (mem_univ i)
  have hfj : (∏ l ∈ univ.erase j, (1 + (idx l : ℝ) * z)) * (1 + (idx j : ℝ) * z) =
      ∏ l : Fin N, (1 + (idx l : ℝ) * z) := by
    rw [mul_comm]; exact Finset.mul_prod_erase univ _ (mem_univ j)
  have hi : 0 < 1 + (idx i : ℝ) * z := by
    have : (0 : ℝ) < idx i := by exact_mod_cast idx_pos i
    nlinarith
  have hj : 0 < 1 + (idx j : ℝ) * z := by
    have : (0 : ℝ) < idx j := by exact_mod_cast idx_pos j
    nlinarith
  have hzi : 0 < z⁻¹ + idx i := by
    have : (0 : ℝ) < idx i := by exact_mod_cast idx_pos i
    have : 0 < z⁻¹ := inv_pos.mpr hz
    linarith
  have hzj : 0 < z⁻¹ + idx j := by
    have : (0 : ℝ) < idx j := by exact_mod_cast idx_pos j
    have : 0 < z⁻¹ := inv_pos.mpr hz
    linarith
  have heq_i : z⁻¹ + idx i = z⁻¹ * (1 + (idx i : ℝ) * z) := by field_simp [hz.ne']
  have heq_j : z⁻¹ + idx j = z⁻¹ * (1 + (idx j : ℝ) * z) := by field_simp [hz.ne']
  rw [Finset.prod_pow, sq]
  have h1 : (∏ l ∈ univ.erase i, (1 + (idx l : ℝ) * z)) * (1 + (idx i : ℝ) * z) =
      (∏ l ∈ univ.erase j, (1 + (idx l : ℝ) * z)) * (1 + (idx j : ℝ) * z) := hfi.trans hfj.symm
  rw [← hfi, heq_i, heq_j]
  change (M.c i j : ℝ) * (∏ l ∈ univ.erase i, (1 + (idx l : ℝ) * z)) *
    (∏ l ∈ univ.erase j, (1 + (idx l : ℝ) * z)) = _
  rw [show ((∏ l ∈ univ.erase i, (1 + (idx l : ℝ) * z)) * (1 + (idx i : ℝ) * z)) ^ 2 =
      ((∏ l ∈ univ.erase i, (1 + (idx l : ℝ) * z)) * (1 + (idx i : ℝ) * z)) *
      ((∏ l ∈ univ.erase j, (1 + (idx l : ℝ) * z)) * (1 + (idx j : ℝ) * z)) by rw [sq, h1]]
  field_simp [hz.ne', hi.ne', hj.ne']
  exact congrArg _ (Finset.prod_congr rfl fun l _ => by ring)

/-- **Lemma 5.1(2)**: for any `δ > 0` and minimal `k` with `1 ≤ k ≤ 2N`,
`k! δ^k exp(-N(N+1)δ) / (ℓ_k (2N+1)² C(2N, k-1) C(2N+k-1, k-1)) ≤ M_h`. -/
theorem mellin_ge_of_delta {N h k : ℕ} (M : MatrixData N) (hh : 1 ≤ h)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N)
    (hmin : ∀ r < k, lamPoly M (Polynomial.X ^ r) = 0)
    (hkne : lamPoly M (Polynomial.X ^ k) ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    (k.factorial : ℝ) * δ ^ k * Real.exp (-(N * (N + 1) : ℝ) * δ) /
      ((Nat.lcmUpto k : ℝ) * (2 * N + 1 : ℝ) ^ 2 *
        ((2 * N).choose (k - 1) : ℝ) * ((2 * N + k - 1).choose (k - 1) : ℝ)) ≤
      absMellin M h := by
  set V₀ : Polynomial ℝ := (invNumPoly M).map (algebraMap ℚ ℝ)
  set V : Polynomial ℝ := V₀.comp (Polynomial.C δ * Polynomial.X)
  have hV_deg : V.natDegree ≤ 2 * N := by
    have hV0_deg : V₀.natDegree ≤ 2 * N :=
      Polynomial.natDegree_map_le.trans (invNumPoly_natDegree_le M)
    exact Polynomial.natDegree_comp_le.trans (by
      have hc : (Polynomial.C δ * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      nlinarith)
  have hV_coeff : V.coeff (k - 1) = δ ^ (k - 1) * ((invNumPoly M).coeff (k - 1) : ℝ) := by
    have hcomp_coeff : ∀ (P : Polynomial ℝ) (c : ℝ) (l : ℕ),
        (P.comp (Polynomial.C c * Polynomial.X)).coeff l = c ^ l * P.coeff l := by
      intro P c l
      induction P using Polynomial.induction_on' with
      | add p q ihp ihq => simp [Polynomial.add_comp, ihp, ihq, mul_add]
      | monomial n a =>
        rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
        by_cases hnl : n = l
        · subst hnl; simp [mul_comm]
        · simp [Ne.symm hnl]
    rw [hcomp_coeff]
    simp [V₀]
  -- Apply shifted Legendre coefficient bound to `V` at `l = k - 1`
  have hleg := coeff_bound_legendre (n := 2 * N) (l := k - 1) V hV_deg (by omega)
  -- Lower bound `|V.coeff (k - 1)|` via `invNumPoly_coeff_minimal` and `abs_lamPoly_pow_ge`
  have hcoeff_lb : δ ^ (k - 1) * ((k.factorial : ℝ) / (Nat.lcmUpto k : ℝ)) ≤ |V.coeff (k - 1)| := by
    rw [hV_coeff, abs_mul, abs_of_pos (pow_pos hδ (k - 1))]
    refine mul_le_mul_of_nonneg_left ?_ (pow_pos hδ (k - 1)).le
    rw [invNumPoly_coeff_minimal M hk1 hmin]
    have hlam_lb := abs_lamPoly_pow_ge M hmin hkne
    have hq_eq : |((-1 : ℚ) ^ k * lamPoly M (Polynomial.X ^ k) : ℚ)| = |lamPoly M (Polynomial.X ^ k)| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [show |(((-1 : ℚ) ^ k * lamPoly M (Polynomial.X ^ k) : ℚ) : ℝ)| =
      ((|(-1 : ℚ) ^ k * lamPoly M (Polynomial.X ^ k)| : ℚ) : ℝ) by exact_mod_cast rfl, hq_eq]
    have hq_r : (k.factorial : ℝ) / (Nat.lcmUpto k : ℝ) ≤ (|lamPoly M (Polynomial.X ^ k)| : ℝ) := by
      have hcast : (((k.factorial : ℚ) / (Nat.lcmUpto k : ℚ)) : ℝ) ≤
          ((|lamPoly M (Polynomial.X ^ k)| : ℚ) : ℝ) := by exact_mod_cast hlam_lb
      simpa using hcast
    exact hq_r
  -- Change of variables `x = (δ * y)⁻¹` to bound `∫_0^1 |V(y)| dy ≤ δ⁻¹ exp(N(N+1)δ) M_h`
  have hI_ub : ∫ y in (0 : ℝ)..1, |V.eval y| ≤
      δ⁻¹ * Real.exp ((N * (N + 1) : ℝ) * δ) * absMellin M h := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hIoc_eq : ∫ y in Set.Ioc (0 : ℝ) 1, |V.eval y| = ∫ y in Set.Ioo (0 : ℝ) 1, |V.eval y| :=
      MeasureTheory.integral_Ioc_eq_integral_Ioo
    rw [hIoc_eq]
    let g : ℝ → ℝ := fun y => (δ * y)⁻¹
    have hg_img : g '' Set.Ioo (0 : ℝ) 1 = Set.Ioi δ⁻¹ := by
      ext x; simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi, g]; constructor
      · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
        exact inv_strictAnti₀ (mul_pos hδ hy0) (by nlinarith)
      · intro hx
        have hxp : 0 < x := lt_trans (inv_pos.mpr hδ) hx
        refine ⟨(δ * x)⁻¹, ⟨inv_pos.mpr (mul_pos hδ hxp), ?_⟩, ?_⟩
        · rw [inv_lt_one_iff₀]; right
          have := (inv_lt_iff_one_lt_mul₀ hδ).mp hx
          linarith
        · field_simp [hδ.ne', hxp.ne']
    have hg_inj : Set.InjOn g (Set.Ioo (0 : ℝ) 1) := by
      intro y₁ hy₁ y₂ hy₂ heq
      have h1 : δ * y₁ = δ * y₂ := inv_injective heq
      exact mul_left_cancel₀ hδ.ne' h1
    have hg_deriv : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivWithinAt g (-(δ * y ^ 2)⁻¹) (Set.Ioo (0 : ℝ) 1) y := by
      intro y hy
      have hyp : 0 < y := hy.1
      have hd : HasDerivAt g (-(δ * y ^ 2)⁻¹) y := by
        have h1 : HasDerivAt (fun t : ℝ => δ * t) δ y := by
          simpa using (hasDerivAt_id y).const_mul δ
        have h2 := h1.inv (mul_pos hδ hyp).ne'
        convert h2 using 1
        field_simp [hδ.ne', hyp.ne']
      exact hd.hasDerivWithinAt
    have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioo hg_deriv hg_inj
      (fun x : ℝ => δ⁻¹ * |ratFun M x| * ∏ l : Fin N, (1 + (idx l : ℝ) / x) ^ 2)
    rw [hg_img] at hcov
    have hmatch : ∫ y in Set.Ioo (0 : ℝ) 1, |V.eval y| =
        ∫ x in Set.Ioi δ⁻¹, δ⁻¹ * |ratFun M x| * ∏ l : Fin N, (1 + (idx l : ℝ) / x) ^ 2 := by
      rw [hcov]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      have hyp : 0 < y := hy.1
      have hV_y : V.eval y = V₀.eval (δ * y) := by
        simp [V, Polynomial.eval_comp]
      rw [hV_y, invNumPoly_eval_pos M (mul_pos hδ hyp)]
      simp only [smul_eq_mul, g]
      have hprod_eq : ∏ l : Fin N, (1 + (idx l : ℝ) / (δ * y)⁻¹) ^ 2 =
          ∏ l : Fin N, (1 + (idx l : ℝ) * (δ * y)) ^ 2 :=
        Finset.prod_congr rfl fun l _ => by rw [div_inv_eq_mul]
      have hpn : 0 ≤ ∏ l : Fin N, (1 + (idx l : ℝ) * (δ * y)) ^ 2 :=
        Finset.prod_nonneg fun _ _ => sq_nonneg _
      rw [hprod_eq, abs_neg, abs_of_pos (inv_pos.mpr (mul_pos hδ (pow_pos hyp 2))),
        abs_mul, abs_of_nonneg hpn, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr (mul_pos hδ hyp)) 2)]
      field_simp [hδ.ne', hyp.ne']
    rw [hmatch]
    have hbound : ∫ x in Set.Ioi δ⁻¹, δ⁻¹ * |ratFun M x| * ∏ l : Fin N, (1 + (idx l : ℝ) / x) ^ 2 ≤
        δ⁻¹ * Real.exp ((N * (N + 1) : ℝ) * δ) * ∫ x in Set.Ioi δ⁻¹, |ratFun M x| := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi fun x hx => ?_
      · have hsub : Set.Ioi δ⁻¹ ⊆ Set.Ioi (0 : ℝ) := fun y hy => lt_trans (inv_pos.mpr hδ) hy
        have hdom := (integrableOn_absMellin M hh).mono_set hsub
        refine (hdom.const_mul (δ⁻¹ * Real.exp ((N * (N + 1) : ℝ) * δ))).mono' ?_ ?_
        · have hc : ContinuousOn (fun x : ℝ => δ⁻¹ * |ratFun M x| * ∏ l : Fin N, (1 + (idx l : ℝ) / x) ^ 2)
              (Set.Ioi δ⁻¹) := by
            refine (continuousOn_const.mul ((ratFun_continuousOn M).mono fun y hy =>
              show (0 : ℝ) ≤ y from (hsub hy).le).abs).mul ?_
            have hprod_c : ∀ (s : Finset (Fin N)),
                ContinuousOn (fun x : ℝ => ∏ l ∈ s, (1 + (idx l : ℝ) / x) ^ 2) (Set.Ioi δ⁻¹) := by
              intro s; classical
              induction s using Finset.induction_on with
              | empty => simpa using continuousOn_const
              | insert a s ha ih =>
                simp_rw [Finset.prod_insert ha]
                refine ((continuousOn_const.add (continuousOn_const.div continuousOn_id
                  fun y hy => (hsub hy).ne')).pow 2).mul ih
            exact hprod_c univ
          exact hc.aestronglyMeasurable measurableSet_Ioi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hxp : 0 < x := hsub hx
          have hfl : 0 ≤ (⌊x / (h : ℝ)⌋ : ℝ) := by
            have : (0 : ℤ) ≤ ⌊x / (h : ℝ)⌋ := Int.floor_nonneg.mpr (div_nonneg hxp.le (Nat.cast_nonneg h))
            exact_mod_cast this
          have hprod_le : ∏ l : Fin N, (1 + (idx l : ℝ) / x) ^ 2 ≤
              Real.exp ((N * (N + 1) : ℝ) * δ) := by
            calc ∏ l : Fin N, (1 + (idx l : ℝ) / x) ^ 2
                ≤ ∏ l : Fin N, Real.exp (2 * (idx l : ℝ) * δ) := by
                  gcongr with l _
                  have h1x : 1 / x ≤ δ := by
                    have := (inv_lt_iff_one_lt_mul₀ hδ).mp hx
                    exact (div_le_iff₀ hxp).mpr (by linarith)
                  have hl_le : (idx l : ℝ) / x ≤ (idx l : ℝ) * δ := by
                    rw [div_eq_mul_one_div]
                    exact mul_le_mul_of_nonneg_left h1x (Nat.cast_nonneg _)
                  have hle : 1 + (idx l : ℝ) / x ≤ Real.exp ((idx l : ℝ) * δ) := by
                    linarith [Real.add_one_le_exp ((idx l : ℝ) * δ)]
                  calc (1 + (idx l : ℝ) / x) ^ 2 ≤ (Real.exp ((idx l : ℝ) * δ)) ^ 2 :=
                        pow_le_pow_left₀ (by positivity) hle 2
                    _ = Real.exp (2 * (idx l : ℝ) * δ) := by
                        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
              _ = Real.exp (∑ l : Fin N, 2 * (idx l : ℝ) * δ) := (Real.exp_sum _ _).symm
              _ = Real.exp ((N * (N + 1) : ℝ) * δ) := by
                  congr 1
                  rw [← Finset.sum_mul, ← Finset.mul_sum]
                  have hsum_idx : ∑ l : Fin N, (idx l : ℝ) = (N * (N + 1) : ℝ) / 2 := by
                    have hnat : 2 * ∑ l : Fin N, idx l = N * (N + 1) := by
                      have : ∑ l : Fin N, idx l = ∑ i ∈ range N, (i + 1) :=
                        Fin.sum_univ_eq_sum_range (fun i => i + 1) N
                      rw [this]
                      have hg := Finset.sum_range_id_mul_two (N + 1)
                      have hshift : ∑ i ∈ range N, (i + 1) = ∑ i ∈ range (N + 1), i := by
                        rw [Finset.sum_range_succ']; simp
                      rw [hshift]; simp only [Nat.add_sub_cancel] at hg; linarith
                    have hr : (2 : ℝ) * ∑ l : Fin N, (idx l : ℝ) = (N * (N + 1) : ℝ) := by
                      exact_mod_cast hnat
                    linarith
                  rw [hsum_idx]; ring
          have hpn : 0 ≤ ∏ l : Fin N, (1 + (idx l : ℝ) / x) ^ 2 :=
            Finset.prod_nonneg fun _ _ => sq_nonneg _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hδ.le) (abs_nonneg _)) hpn)]
          have h1 : |ratFun M x| ≤ (1 + (⌊x / (h : ℝ)⌋ : ℝ)) * |ratFun M x| := by
            nlinarith [abs_nonneg (ratFun M x)]
          calc δ⁻¹ * |ratFun M x| * ∏ l : Fin N, (1 + (idx l : ℝ) / x) ^ 2
              ≤ δ⁻¹ * |ratFun M x| * Real.exp ((N * (N + 1) : ℝ) * δ) :=
                mul_le_mul_of_nonneg_left hprod_le (mul_nonneg (inv_nonneg.mpr hδ.le) (abs_nonneg _))
            _ = δ⁻¹ * Real.exp ((N * (N + 1) : ℝ) * δ) * |ratFun M x| := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
      · have hsub : Set.Ioi δ⁻¹ ⊆ Set.Ioi (0 : ℝ) := fun y hy => lt_trans (inv_pos.mpr hδ) hy
        have hint : IntegrableOn (fun x : ℝ => |ratFun M x|) (Set.Ioi δ⁻¹) volume := by
          refine ((integrableOn_absMellin M hh).mono_set hsub).mono' ?_ ?_
          · exact ((ratFun_continuousOn M).mono fun y hy =>
              show (0 : ℝ) ≤ y from (hsub hy).le).abs.aestronglyMeasurable
              measurableSet_Ioi
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            have hxp : 0 < x := hsub hx
            have hfl : 0 ≤ (⌊x / (h : ℝ)⌋ : ℝ) := by
              have : (0 : ℤ) ≤ ⌊x / (h : ℝ)⌋ := Int.floor_nonneg.mpr (div_nonneg hxp.le (Nat.cast_nonneg h))
              exact_mod_cast this
            rw [Real.norm_eq_abs, abs_abs]
            nlinarith [abs_nonneg (ratFun M x)]
        exact hint.const_mul _
      · have hprod_le : ∏ l : Fin N, (1 + (idx l : ℝ) / x) ^ 2 ≤
            Real.exp ((N * (N + 1) : ℝ) * δ) := by
          have hxp : 0 < x := lt_trans (inv_pos.mpr hδ) hx
          calc ∏ l : Fin N, (1 + (idx l : ℝ) / x) ^ 2
              ≤ ∏ l : Fin N, Real.exp (2 * (idx l : ℝ) * δ) := by
                gcongr with l _
                have h1x : 1 / x ≤ δ := by
                  have := (inv_lt_iff_one_lt_mul₀ hδ).mp hx
                  exact (div_le_iff₀ hxp).mpr (by linarith)
                have hl_le : (idx l : ℝ) / x ≤ (idx l : ℝ) * δ := by
                  rw [div_eq_mul_one_div]
                  exact mul_le_mul_of_nonneg_left h1x (Nat.cast_nonneg _)
                have hle : 1 + (idx l : ℝ) / x ≤ Real.exp ((idx l : ℝ) * δ) := by
                  linarith [Real.add_one_le_exp ((idx l : ℝ) * δ)]
                calc (1 + (idx l : ℝ) / x) ^ 2 ≤ (Real.exp ((idx l : ℝ) * δ)) ^ 2 :=
                      pow_le_pow_left₀ (by positivity) hle 2
                  _ = Real.exp (2 * (idx l : ℝ) * δ) := by
                      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
            _ = Real.exp (∑ l : Fin N, 2 * (idx l : ℝ) * δ) := (Real.exp_sum _ _).symm
            _ = Real.exp ((N * (N + 1) : ℝ) * δ) := by
                congr 1; rw [← Finset.sum_mul, ← Finset.mul_sum]
                have hsum_idx : ∑ l : Fin N, (idx l : ℝ) = (N * (N + 1) : ℝ) / 2 := by
                  have hnat : 2 * ∑ l : Fin N, idx l = N * (N + 1) := by
                    have : ∑ l : Fin N, idx l = ∑ i ∈ range N, (i + 1) :=
                      Fin.sum_univ_eq_sum_range (fun i => i + 1) N
                    rw [this]
                    have hg := Finset.sum_range_id_mul_two (N + 1)
                    have hshift : ∑ i ∈ range N, (i + 1) = ∑ i ∈ range (N + 1), i := by
                      rw [Finset.sum_range_succ']; simp
                    rw [hshift]; simp only [Nat.add_sub_cancel] at hg; linarith
                  have hr : (2 : ℝ) * ∑ l : Fin N, (idx l : ℝ) = (N * (N + 1) : ℝ) := by
                    exact_mod_cast hnat
                  linarith
                rw [hsum_idx]; ring
        calc δ⁻¹ * |ratFun M x| * ∏ l : Fin N, (1 + (idx l : ℝ) / x) ^ 2
            ≤ δ⁻¹ * |ratFun M x| * Real.exp ((N * (N + 1) : ℝ) * δ) :=
              mul_le_mul_of_nonneg_left hprod_le (mul_nonneg (inv_nonneg.mpr hδ.le) (abs_nonneg _))
          _ = _ := by ring
    have hmono : ∫ x in Set.Ioi δ⁻¹, |ratFun M x| ≤ absMellin M h := by
      have hsub : Set.Ioi δ⁻¹ ⊆ Set.Ioi (0 : ℝ) := fun y hy => lt_trans (inv_pos.mpr hδ) hy
      unfold absMellin
      calc ∫ x in Set.Ioi δ⁻¹, |ratFun M x|
          ≤ ∫ x in Set.Ioi δ⁻¹, (1 + (⌊x / (h : ℝ)⌋ : ℝ)) * |ratFun M x| := by
              refine setIntegral_mono_on ?_ ((integrableOn_absMellin M hh).mono_set hsub)
                measurableSet_Ioi fun x hx => ?_
              · refine ((integrableOn_absMellin M hh).mono_set hsub).mono'
                  (((ratFun_continuousOn M).mono fun y hy =>
                    show (0 : ℝ) ≤ y from (hsub hy).le).abs.aestronglyMeasurable
                    measurableSet_Ioi) ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
                have hyp : 0 < y := hsub hy
                have hfl : 0 ≤ (⌊y / (h : ℝ)⌋ : ℝ) := by
                  have : (0 : ℤ) ≤ ⌊y / (h : ℝ)⌋ := Int.floor_nonneg.mpr (div_nonneg hyp.le (Nat.cast_nonneg h))
                  exact_mod_cast this
                rw [Real.norm_eq_abs, abs_abs]; nlinarith [abs_nonneg (ratFun M y)]
              · have hxp : 0 < x := hsub hx
                have hfl : 0 ≤ (⌊x / (h : ℝ)⌋ : ℝ) := by
                  have : (0 : ℤ) ≤ ⌊x / (h : ℝ)⌋ := Int.floor_nonneg.mpr (div_nonneg hxp.le (Nat.cast_nonneg h))
                  exact_mod_cast this
                nlinarith [abs_nonneg (ratFun M x)]
        _ ≤ ∫ x in Set.Ioi (0 : ℝ), (1 + (⌊x / (h : ℝ)⌋ : ℝ)) * |ratFun M x| :=
              setIntegral_mono_set (integrableOn_absMellin M hh)
                (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
                    have hfl : 0 ≤ (⌊x / (h : ℝ)⌋ : ℝ) := by
                      have : (0 : ℤ) ≤ ⌊x / (h : ℝ)⌋ := Int.floor_nonneg.mpr (div_nonneg hx.le (Nat.cast_nonneg h))
                      exact_mod_cast this
                    exact mul_nonneg (by linarith) (abs_nonneg _))
                (Filter.Eventually.of_forall hsub)
    exact hbound.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
  -- Combine `hcoeff_lb`, `hleg`, and `hI_ub`
  set Cleg : ℝ := (2 * N + 1 : ℝ) ^ 2 * ((2 * N).choose (k - 1) : ℝ) * ((2 * N + k - 1).choose (k - 1) : ℝ)
  have hCleg_pos : 0 < Cleg := by
    have h1 : 0 < (2 * N).choose (k - 1) := Nat.choose_pos (by omega)
    have h2 : 0 < (2 * N + k - 1).choose (k - 1) := Nat.choose_pos (by omega)
    positivity
  have hleg' : |V.coeff (k - 1)| ≤ Cleg * ∫ y in (0 : ℝ)..1, |V.eval y| := by
    have hidx : 2 * N + (k - 1) = 2 * N + k - 1 := by omega
    rw [hidx] at hleg
    simpa only [Cleg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hleg
  have hcomb : δ ^ (k - 1) * ((k.factorial : ℝ) / (Nat.lcmUpto k : ℝ)) ≤
      Cleg * (δ⁻¹ * Real.exp ((N * (N + 1) : ℝ) * δ) * absMellin M h) :=
    hcoeff_lb.trans (hleg'.trans (mul_le_mul_of_nonneg_left hI_ub hCleg_pos.le))
  have hlcm_pos : (0 : ℝ) < Nat.lcmUpto k := by exact_mod_cast Nat.lcmUpto_pos k
  have hden_pos : (0 : ℝ) < (Nat.lcmUpto k : ℝ) * (2 * N + 1 : ℝ) ^ 2 *
      ((2 * N).choose (k - 1) : ℝ) * ((2 * N + k - 1).choose (k - 1) : ℝ) := by
    have h1 : 0 < (2 * N).choose (k - 1) := Nat.choose_pos (by omega)
    have h2 : 0 < (2 * N + k - 1).choose (k - 1) := Nat.choose_pos (by omega)
    positivity
  rw [div_le_iff₀ hden_pos]
  have hpow : δ ^ k = δ * δ ^ (k - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
  have hexp_mul : Real.exp (-(N * (N + 1) : ℝ) * δ) * Real.exp ((N * (N + 1) : ℝ) * δ) = 1 := by
    rw [← Real.exp_add]; simp
  calc (k.factorial : ℝ) * δ ^ k * Real.exp (-(N * (N + 1) : ℝ) * δ)
      = δ * (Nat.lcmUpto k : ℝ) * Real.exp (-(N * (N + 1) : ℝ) * δ) *
          (δ ^ (k - 1) * ((k.factorial : ℝ) / (Nat.lcmUpto k : ℝ))) := by
          rw [hpow]; field_simp [hlcm_pos.ne']
    _ ≤ δ * (Nat.lcmUpto k : ℝ) * Real.exp (-(N * (N + 1) : ℝ) * δ) *
          (Cleg * (δ⁻¹ * Real.exp ((N * (N + 1) : ℝ) * δ) * absMellin M h)) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = absMellin M h * ((Nat.lcmUpto k : ℝ) * (2 * N + 1 : ℝ) ^ 2 *
          ((2 * N).choose (k - 1) : ℝ) * ((2 * N + k - 1).choose (k - 1) : ℝ)) := by
          have : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ.ne'
          calc _ = (δ * δ⁻¹) * (Real.exp (-(N * (N + 1) : ℝ) * δ) * Real.exp ((N * (N + 1) : ℝ) * δ)) *
                  (absMellin M h * ((Nat.lcmUpto k : ℝ) * Cleg)) := by ring
            _ = absMellin M h * ((Nat.lcmUpto k : ℝ) * Cleg) := by rw [this, hexp_mul, one_mul, one_mul]
            _ = _ := by unfold Cleg; ring

/-- Elementary monotonicity helper: for `0 < k ≤ u ≤ A`,
`k * log(A / k) ≤ u * (log(A / u) + 1)`. -/
lemma mul_log_div_le_of_le {k u A : ℝ} (hk : 0 < k) (hku : k ≤ u) (huA : u ≤ A) :
    k * Real.log (A / k) ≤ u * (Real.log (A / u) + 1) := by
  have hu : 0 < u := lt_of_lt_of_le hk hku
  have hA : 0 < A := lt_of_lt_of_le hu huA
  have hsplit : Real.log (A / k) = Real.log (A / u) + Real.log (u / k) := by
    rw [← Real.log_mul (div_pos hA hu).ne' (div_pos hu hk).ne']
    congr 1; field_simp [hu.ne', hk.ne']
  rw [hsplit, mul_add]
  have h1 : k * Real.log (u / k) ≤ u - k := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hu hk)
    calc k * Real.log (u / k) ≤ k * (u / k - 1) := mul_le_mul_of_nonneg_left hlog hk.le
      _ = u - k := by field_simp [hk.ne']
  have hnn : 0 ≤ Real.log (A / u) := Real.log_nonneg ((one_le_div hu).mpr huA)
  have h2 : k * Real.log (A / u) ≤ u * Real.log (A / u) := mul_le_mul_of_nonneg_right hku hnn
  linarith

/-- **Lemma 5.1(3)**: `-log M_h ≤ 14 * (log(2N) + k * log(4eN/k))`. -/
theorem neg_log_mellin_le {N h k : ℕ} (M : MatrixData N) (hN : 2 ≤ N) (hh : 1 ≤ h)
    (hk1 : 2 ≤ k) (hk2 : k ≤ 2 * N - 1)
    (hmin : ∀ r < k, lamPoly M (Polynomial.X ^ r) = 0)
    (hkne : lamPoly M (Polynomial.X ^ k) ≠ 0) :
    -Real.log (absMellin M h) ≤
      14 * (Real.log (2 * (N : ℝ)) + (k : ℝ) * Real.log (4 * Real.exp 1 * (N : ℝ) / (k : ℝ))) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hk_half : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
    have : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * (k - 1))
    linarith
  have hk_le_2N : (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * N)
  set δ : ℝ := (k : ℝ) / (N : ℝ) ^ 2
  have hδ : 0 < δ := div_pos hkpos (pow_pos hNpos 2)
  have hlb := mellin_ge_of_delta M hh (by omega) (by omega) hmin hkne hδ
  have hlcm_pos : (0 : ℝ) < Nat.lcmUpto k := by exact_mod_cast Nat.lcmUpto_pos k
  have hc1_pos : (0 : ℝ) < ((2 * N).choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc2_pos : (0 : ℝ) < ((2 * N + k - 1).choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hlhs_pos : 0 < (k.factorial : ℝ) * δ ^ k * Real.exp (-(N * (N + 1) : ℝ) * δ) /
      ((Nat.lcmUpto k : ℝ) * (2 * N + 1 : ℝ) ^ 2 *
        ((2 * N).choose (k - 1) : ℝ) * ((2 * N + k - 1).choose (k - 1) : ℝ)) := by positivity
  have hlog := Real.log_le_log hlhs_pos hlb
  rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at hlog
  push_cast at hlog
  set L : ℝ := Real.log (4 * Real.exp 1 * (N : ℝ) / (k : ℝ))
  have hL_ge1 : 1 ≤ L := by
    have hge : Real.exp 1 ≤ 4 * Real.exp 1 * (N : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hkpos]; nlinarith [Real.exp_pos 1]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos 1) hge
  have hlog2N_pos : 0 ≤ Real.log (2 * (N : ℝ)) := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact Real.log_nonneg (by linarith)
  have hlog2N1 : 2 * Real.log (2 * (N : ℝ) + 1) ≤ 4 * Real.log (2 * (N : ℝ)) := by
    have hle : 2 * (N : ℝ) + 1 ≤ (2 * (N : ℝ)) ^ 2 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
    calc 2 * Real.log (2 * (N : ℝ) + 1)
        ≤ 2 * Real.log ((2 * (N : ℝ)) ^ 2) := by gcongr
      _ = 4 * Real.log (2 * (N : ℝ)) := by rw [Real.log_pow]; push_cast; ring
  have hlcm : Real.log (Nat.lcmUpto k : ℝ) ≤ 5 * (k : ℝ) := log_lcmUpto_le_five_mul k
  have hNδ : (N : ℝ) * ((N : ℝ) + 1) * δ ≤ 2 * (k : ℝ) := by
    simp only [δ]
    have hle : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    calc (N : ℝ) * ((N : ℝ) + 1) * ((k : ℝ) / (N : ℝ) ^ 2)
        = ((N : ℝ) + 1) / (N : ℝ) * (k : ℝ) := by field_simp [hNpos.ne']
      _ ≤ 2 * (k : ℝ) := by
          gcongr; exact (div_le_iff₀ hNpos).mpr hle
  have hc1 : Real.log ((2 * N).choose (k - 1) : ℝ) ≤ (k : ℝ) * L := by
    have hb := choose_le_exp_mul_div_pow (a := 2 * N) (b := k - 1) (by omega) (by omega)
    have hbase : Real.exp 1 * ((2 * N : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) ≤
        4 * Real.exp 1 * (N : ℝ) / (k : ℝ) := by
      push_cast
      rw [div_le_div_iff₀ hkm1_pos hkpos]
      have hmul : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by linarith
      calc Real.exp 1 * (2 * (N : ℝ)) * (k : ℝ)
          ≤ Real.exp 1 * (2 * (N : ℝ)) * (2 * ((k - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = 4 * Real.exp 1 * (N : ℝ) * ((k - 1 : ℕ) : ℝ) := by ring
    have h1 := Real.log_le_log hc1_pos hb
    rw [Real.log_pow] at h1
    have h2 : Real.log (Real.exp 1 * ((2 * N : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤ L :=
      Real.log_le_log (by positivity) hbase
    have hkm1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ k)
    calc Real.log ((2 * N).choose (k - 1) : ℝ)
        ≤ ((k - 1 : ℕ) : ℝ) * L := h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
      _ ≤ (k : ℝ) * L := mul_le_mul_of_nonneg_right hkm1_le (by linarith)
  have hc2 : Real.log ((2 * N + k - 1).choose (k - 1) : ℝ) ≤ 2 * (k : ℝ) * L := by
    have hb := choose_le_exp_mul_div_pow (a := 2 * N + k - 1) (b := k - 1) (by omega) (by omega)
    have hbase : Real.exp 1 * ((2 * N + k - 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) ≤
        2 * (4 * Real.exp 1 * (N : ℝ) / (k : ℝ)) := by
      have ha_le : ((2 * N + k - 1 : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
        exact_mod_cast (by omega : 2 * N + k - 1 ≤ 4 * N)
      have hdiv : Real.exp 1 * ((2 * N + k - 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) ≤
          Real.exp 1 * (4 * (N : ℝ)) / ((k : ℝ) / 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ha_le (Real.exp_pos 1).le)
          (by positivity) hk_half
      refine hdiv.trans_eq ?_; ring
    have h1 := Real.log_le_log hc2_pos hb
    rw [Real.log_pow] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : Real.log (Real.exp 1 * ((2 * N + k - 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤ 2 * L := by
      have ha_pos : (0 : ℝ) < ((2 * N + k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * N + k - 1)
      calc _ ≤ Real.log (2 * (4 * Real.exp 1 * (N : ℝ) / (k : ℝ))) :=
              Real.log_le_log (div_pos (mul_pos (Real.exp_pos 1) ha_pos) hkm1_pos) hbase
        _ = Real.log 2 + L := Real.log_mul (by norm_num) (div_pos (mul_pos (by positivity) hNpos) hkpos).ne'
        _ ≤ 2 * L := by linarith
    have hkm1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ k)
    calc Real.log ((2 * N + k - 1).choose (k - 1) : ℝ)
        ≤ ((k - 1 : ℕ) : ℝ) * (2 * L) := h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
      _ ≤ (k : ℝ) * (2 * L) := mul_le_mul_of_nonneg_right hkm1_le (by linarith)
      _ = 2 * (k : ℝ) * L := by ring
  have hfac_d : -(Real.log (k.factorial : ℝ) + (k : ℝ) * Real.log δ) ≤ 3 * (k : ℝ) * L := by
    have hfg := log_factorial_ge k (by omega)
    have hld : Real.log δ = Real.log (k : ℝ) - 2 * Real.log (N : ℝ) := by
      simp only [δ]; rw [Real.log_div hkpos.ne' (by positivity), Real.log_pow]; push_cast; ring
    have hlnk : Real.log ((N : ℝ) / (k : ℝ)) ≤ L := by
      apply Real.log_le_log (by positivity)
      have he1 : (1 : ℝ) ≤ 4 * Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact div_le_div_of_nonneg_right (by nlinarith) hkpos.le
    rw [hld]
    have hsub : -(Real.log (k.factorial : ℝ) + (k : ℝ) * (Real.log (k : ℝ) - 2 * Real.log (N : ℝ))) ≤
        (k : ℝ) + 2 * (k : ℝ) * (Real.log (N : ℝ) - Real.log (k : ℝ)) := by linarith
    rw [← Real.log_div hNpos.ne' hkpos.ne'] at hsub
    nlinarith
  nlinarith

/-! ### Part 5: Theorem 1.2 (Integer-grid Mellin lower bound) -/

/-- Helper: if `Q ≠ 0` is an integer and `p^(f p) ∣ Q` for every prime `p ∈ S`,
then `∑_{p ∈ S} f p * log p ≤ log |Q|`. -/
lemma sum_val_mul_log_le_log_abs {Q : ℤ} (hQ : Q ≠ 0) (S : Finset ℕ) (f : ℕ → ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, (p : ℤ) ^ f p ∣ Q) :
    ∑ p ∈ S, (f p : ℝ) * Real.log (p : ℝ) ≤ Real.log |(Q : ℝ)| := by
  have hQabs_pos : 0 < Q.natAbs := Int.natAbs_pos.mpr hQ
  have hprod_dvd : ∏ p ∈ S, p ^ f p ∣ Q.natAbs := by
    classical
    have hgen : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∀ p ∈ T, (p : ℤ) ^ f p ∣ Q) →
        ∏ p ∈ T, p ^ f p ∣ Q.natAbs := by
      intro T hTp hTd
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha_p : a.Prime := hTp a (mem_insert_self a s)
        have ha_d : a ^ f a ∣ Q.natAbs := by
          have := hTd a (mem_insert_self a s)
          exact_mod_cast (Int.natCast_dvd.mp this)
        have hs_d : ∏ p ∈ s, p ^ f p ∣ Q.natAbs :=
          ih (fun p hp => hTp p (mem_insert_of_mem hp)) (fun p hp => hTd p (mem_insert_of_mem hp))
        have hcop : Nat.Coprime (a ^ f a) (∏ p ∈ s, p ^ f p) :=
          Nat.Coprime.prod_right fun p hp =>
            (((Nat.coprime_primes ha_p (hTp p (mem_insert_of_mem hp))).mpr
              (fun heq => ha (heq ▸ hp))).pow_left _).pow_right _
        exact hcop.mul_dvd_of_dvd_of_dvd ha_d hs_d
    exact hgen S hS hdvd
  have hprod_le : ∏ p ∈ S, p ^ f p ≤ Q.natAbs := Nat.le_of_dvd hQabs_pos hprod_dvd
  have hprod_le_r : (∏ p ∈ S, (p : ℝ) ^ f p) ≤ |(Q : ℝ)| := by
    have h1 : ((∏ p ∈ S, p ^ f p : ℕ) : ℝ) ≤ (Q.natAbs : ℝ) := by exact_mod_cast hprod_le
    have h2 : (Q.natAbs : ℝ) = |(Q : ℝ)| := by
      have hz : ((Q.natAbs : ℤ) : ℝ) = (|Q| : ℝ) := by exact_mod_cast Int.natCast_natAbs Q
      simp [Int.cast_abs]
    simpa [Nat.cast_prod, Nat.cast_pow, h2] using h1
  have hprod_pos : 0 < ∏ p ∈ S, (p : ℝ) ^ f p :=
    Finset.prod_pos fun p hp => pow_pos (by exact_mod_cast (hS p hp).pos) _
  have hlog := Real.log_le_log hprod_pos hprod_le_r
  rw [Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (hS p hp).pos.ne'))] at hlog
  simpa only [Real.log_pow] using hlog

/-- Helper: `Complementary M 1` holds automatically for every `MatrixData N`. -/
lemma complementary_one {N : ℕ} (M : MatrixData N) : Complementary M 1 := by
  refine ⟨?_, fun a ha1 ha2 => by omega⟩
  unfold residueSum rho
  have hall : univ.filter (fun i : Fin N => (if idx i % 1 = 0 then 1 else idx i % 1) = 1) = univ := by
    ext i; simp [Nat.mod_one]
  rw [hall]
  exact sum_poleCoeff M

set_option maxHeartbeats 800000 in
/-- **Theorem 1.2**: On the integer grid `h = 1`, exact logarithmic cancellation `B_p = 0`
for all primes `p ≤ N` with `Q ≠ 0` forces `M_1 ≥ exp(-C * N * log(log N) / log N)`. -/
theorem integer_grid_mellin_lower_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
    ∀ (M : MatrixData N), mass M ≠ 0 →
    (∀ p : ℕ, p.Prime → p ≤ N → logCoeff M 1 p = 0) →
    Real.exp (-C * ((N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ))) ≤
      absMellin M 1 := by
  refine ⟨25000, by norm_num, ⌈Real.exp 400⌉₊, fun N hN M hQ hB => ?_⟩
  have hlogN_ge : (400 : ℝ) ≤ Real.log (N : ℝ) := by
    have hexp_le : Real.exp 400 ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hN)
    calc (400 : ℝ) = Real.log (Real.exp 400) := (Real.log_exp 400).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 400) hexp_le
  have hN_ge2 : 2 ≤ N := by
    by_contra hlt
    have : (N : ℝ) ≤ 1 := by exact_mod_cast (by omega : N ≤ 1)
    have hlog_le0 : Real.log (N : ℝ) ≤ 0 := by
      by_cases h0 : N = 0
      · simp [h0]
      · exact Real.log_nonpos (Nat.cast_nonneg N) this
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hloglogN_ge1 : 1 ≤ Real.log (Real.log (N : ℝ)) := by
    have he_le : Real.exp 1 ≤ Real.log (N : ℝ) := by
      have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.log (N : ℝ)) := Real.log_le_log (Real.exp_pos 1) he_le
  -- Trivial case: `M_1 ≥ 1`
  by_cases hM1 : 1 ≤ absMellin M 1
  · refine (Real.exp_le_one_iff.mpr ?_).trans hM1
    have hterm_nn : 0 ≤ (N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) := by positivity
    nlinarith
  push Not at hM1
  have hQ_ge1 : (1 : ℝ) ≤ |(mass M : ℝ)| := by
    have h1 : (1 : ℕ) ≤ (mass M).natAbs := Int.natAbs_pos.mpr hQ
    have hz : ((mass M).natAbs : ℝ) = |(mass M : ℝ)| := by simp [Int.cast_abs]
    rw [← hz]; exact_mod_cast h1
  have hlogQ_le : Real.log |(mass M : ℝ)| ≤ 18 * (N : ℝ) := by
    have hab := abs_mass_le_exp_mul_mellin M hN_ge2 (le_refl 1)
    have hle : |(mass M : ℝ)| ≤ Real.exp (18 * (N : ℝ)) := by nlinarith [Real.exp_pos (18 * (N : ℝ))]
    calc Real.log |(mass M : ℝ)| ≤ Real.log (Real.exp (18 * (N : ℝ))) :=
            Real.log_le_log (by linarith) hle
      _ = 18 * (N : ℝ) := Real.log_exp _
  rcases exists_minimal_moment M hQ with ⟨k, hk2, hkN, hkne, hkmin⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  -- Step 1: force `k ≤ 1000 * N / log N`
  have hk_ub : (k : ℝ) ≤ 1000 * (N : ℝ) / Real.log (N : ℝ) := by
    by_contra hgt
    push Not at hgt
    set S := (Nat.primesLE (k / 2)).filter (fun p : ℕ => √(N : ℝ) < (p : ℝ))
    have hdvd_S : ∀ p ∈ S, (p : ℤ) ^ (k / p - 1) ∣ mass M := by
      intro p hp
      have hpL : p ∈ Nat.primesLE (k / 2) := (mem_filter.mp hp).1
      have hpr : p.Prime := (Nat.mem_primesLE.mp hpL).2
      have hple : p ≤ k / 2 := (Nat.mem_primesLE.mp hpL).1
      have hpgt : √(N : ℝ) < (p : ℝ) := (mem_filter.mp hp).2
      have hpN : N < p ^ 2 := by
        have hsq : (N : ℝ) < (p : ℝ) ^ 2 := by
          have := pow_lt_pow_left₀ hpgt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
          rwa [Real.sq_sqrt hNpos.le] at this
        exact_mod_cast hsq
      have hcong := fractional_grid_congruence M (le_refl 1) hpr hpN
        hpr.not_dvd_one (complementary_one M) hkmin
      have hBp : logCoeff M 1 p = 0 := hB p hpr (by omega)
      rw [hBp, mul_zero, sub_zero] at hcong
      exact MemLocPow.int_dvd_of_memLocPow hpr hcong
    have hsum_Q := sum_val_mul_log_le_log_abs hQ S (fun p => k / p - 1)
      (fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2) hdvd_S
    have hsum_lb : (k : ℝ) / 3 * ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) ≤
        ∑ p ∈ S, ((k / p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr : p.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
      have hple : p ≤ k / 2 := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1
      have hpp : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      have hq2 : 2 ≤ k / p := (Nat.le_div_iff_mul_le hpr.pos).mpr (by omega)
      have hlt : k < p * (k / p + 1) := by
        have := Nat.div_add_mod k p
        have := Nat.mod_lt k hpr.pos
        nlinarith
      have hreal : (k : ℝ) / (3 * (p : ℝ)) ≤ ((k / p - 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : (k : ℝ) ≤ (p : ℝ) * (((k / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt.le
        have h2 : (2 : ℝ) ≤ ((k / p : ℕ) : ℝ) := by exact_mod_cast hq2
        have h3 : ((k / p - 1 : ℕ) : ℝ) = ((k / p : ℕ) : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k / p)]; simp
        rw [h3]; nlinarith
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      calc (k : ℝ) / 3 * (Real.log (p : ℝ) / (p : ℝ))
          = ((k : ℝ) / (3 * (p : ℝ))) * Real.log (p : ℝ) := by ring
        _ ≤ ((k / p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right hreal hlogp
    have hsq_ge2 : (2 : ℝ) ≤ √(N : ℝ) := by
      have h1 := log_le_sqrt hNpos; linarith
    have hk2_real : (k : ℝ) / (2 * √(N : ℝ)) ≥ (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have hlog_q := log_le_four_rpow_quarter hNpos
      have hsq_eq : √(N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hNpos, show (1 : ℝ) / 4 + 1 / 4 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
      have h1 : 500 * (N : ℝ) / (√(N : ℝ) * Real.log (N : ℝ)) ≤ (k : ℝ) / (2 * √(N : ℝ)) := by
        have := div_le_div_of_nonneg_right hgt.le (by positivity : (0 : ℝ) ≤ 2 * √(N : ℝ))
        refine le_trans ?_ this
        have hsp : 0 < √(N : ℝ) := by linarith
        field_simp [hsp.ne', hlogN_pos.ne']; linarith
      refine le_trans ?_ h1
      rw [le_div_iff₀ (by positivity)]
      have hsqN : √(N : ℝ) * √(N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
      have hlog_le_4q : √(N : ℝ) * Real.log (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ 500 * (N : ℝ) := by
        have hsq_pos : 0 < (N : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hNpos _
        have hrpow_sq : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = √(N : ℝ) := hsq_eq.symm
        calc √(N : ℝ) * Real.log (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4)
            ≤ √(N : ℝ) * (4 * (N : ℝ) ^ ((1 : ℝ) / 4)) * (N : ℝ) ^ ((1 : ℝ) / 4) := by gcongr
          _ = 4 * √(N : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4)) := by ring
          _ = 4 * (√(N : ℝ) * √(N : ℝ)) := by rw [hrpow_sq]; ring
          _ = 4 * (N : ℝ) := by rw [hsqN]
          _ ≤ 500 * (N : ℝ) := by linarith
      nlinarith [hlog_le_4q]
    have hN4_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have hlog_q := log_le_four_rpow_quarter hNpos
      linarith
    have hk2_ge2 : (2 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by
      have : (2 : ℝ) * √(N : ℝ) ≤ (k : ℝ) / 2 := by
        have h2 : (N : ℝ) ^ ((1 : ℝ) / 4) * (2 * √(N : ℝ)) ≤ (k : ℝ) :=
          (le_div_iff₀ (by positivity)).mp hk2_real
        nlinarith [Real.sqrt_nonneg (N : ℝ)]
      have hnat : 4 ≤ k := by
        have : (4 : ℝ) ≤ (k : ℝ) := by linarith
        exact_mod_cast this
      exact_mod_cast (by omega : 2 ≤ k / 2)
    have hS_eq : ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) =
        (∑ p ∈ Nat.primesLE (k / 2), Real.log (p : ℝ) / (p : ℝ)) -
        (∑ p ∈ Nat.primesLE ⌊√(N : ℝ)⌋₊, Real.log (p : ℝ) / (p : ℝ)) := by
      have hsub : Nat.primesLE ⌊√(N : ℝ)⌋₊ ⊆ Nat.primesLE (k / 2) := by
        intro p hp
        rcases Nat.mem_primesLE.mp hp with ⟨hle, hpr⟩
        refine Nat.mem_primesLE.mpr ⟨?_, hpr⟩
        have hpr_le : (p : ℝ) ≤ √(N : ℝ) :=
          (by exact_mod_cast hle : (p : ℝ) ≤ ⌊√(N : ℝ)⌋₊).trans (Nat.floor_le (Real.sqrt_nonneg _))
        have h2 : (N : ℝ) ^ ((1 : ℝ) / 4) * (2 * √(N : ℝ)) ≤ (k : ℝ) :=
          (le_div_iff₀ (by positivity)).mp hk2_real
        have h2p : (p : ℝ) ≤ (k : ℝ) / 2 := by nlinarith [Real.sqrt_nonneg (N : ℝ)]
        have hnat : p ≤ k / 2 := by
          have : 2 * p ≤ k := by
            have : (2 * p : ℝ) ≤ (k : ℝ) := by linarith
            exact_mod_cast this
          omega
        exact hnat
      have hsdiff : S = Nat.primesLE (k / 2) \ Nat.primesLE ⌊√(N : ℝ)⌋₊ := by
        ext p; simp only [S, mem_filter, mem_sdiff, Nat.mem_primesLE]
        constructor
        · rintro ⟨⟨hle, hpr⟩, hpgt⟩
          refine ⟨⟨hle, hpr⟩, fun ⟨hf, _⟩ => ?_⟩
          have : (p : ℝ) ≤ √(N : ℝ) :=
            (by exact_mod_cast hf : (p : ℝ) ≤ ⌊√(N : ℝ)⌋₊).trans (Nat.floor_le (Real.sqrt_nonneg _))
          linarith
        · rintro ⟨⟨hle, hpr⟩, hnot⟩
          refine ⟨⟨hle, hpr⟩, ?_⟩
          by_contra hle'
          push Not at hle'
          exact hnot ⟨(Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr hle', hpr⟩
      rw [hsdiff, Finset.sum_sdiff_eq_sub hsub]
    have hm1 := abs_sum_log_div_prime_sub_log_nat (n := k / 2) (by exact_mod_cast hk2_ge2)
    have hm2 := abs_sum_log_div_prime_sub_log_real hsq_ge2
    have hlog_k2_ge : Real.log (k / 2 : ℕ) - Real.log √(N : ℝ) ≥ Real.log (N : ℝ) / 4 - 1 := by
      have hk2_lb : (k : ℝ) / 2 - 1 ≤ ((k / 2 : ℕ) : ℝ) := by
        have := Nat.div_add_mod k 2
        have := Nat.mod_lt k (by norm_num : 0 < 2)
        have : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ 2 * (k / 2) + 1)
        linarith
      have hk2_lb2 : (k : ℝ) / 4 ≤ ((k / 2 : ℕ) : ℝ) := by
        have h4 : (4 : ℝ) ≤ (k : ℝ) := by
          have : (2 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := hk2_ge2
          have : 4 ≤ k := by
            have : 2 ≤ k / 2 := by exact_mod_cast this
            omega
          exact_mod_cast this
        linarith
      have hdiv_ge : (N : ℝ) ^ ((1 : ℝ) / 4) / 2 ≤ ((k / 2 : ℕ) : ℝ) / √(N : ℝ) := by
        calc (N : ℝ) ^ ((1 : ℝ) / 4) / 2 ≤ ((k : ℝ) / (2 * √(N : ℝ))) / 2 := by linarith
          _ = ((k : ℝ) / 4) / √(N : ℝ) := by ring
          _ ≤ ((k / 2 : ℕ) : ℝ) / √(N : ℝ) := by gcongr
      rw [← Real.log_div (by linarith) (by linarith)]
      have hlog := Real.log_le_log (by positivity) hdiv_ge
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hNpos] at hlog
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hS_lb : Real.log (N : ℝ) / 5 ≤ ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) := by
      rw [abs_le] at hm1 hm2
      rw [hS_eq]
      linarith
    have hprod_bd : (k : ℝ) * Real.log (N : ℝ) / 15 ≤ 18 * (N : ℝ) := by
      calc (k : ℝ) * Real.log (N : ℝ) / 15
          = (k : ℝ) / 3 * (Real.log (N : ℝ) / 5) := by ring
        _ ≤ (k : ℝ) / 3 * ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) :=
            mul_le_mul_of_nonneg_left hS_lb (by positivity)
        _ ≤ 18 * (N : ℝ) := (hsum_lb.trans hsum_Q).trans hlogQ_le
    have hcontra : 1000 * (N : ℝ) < (k : ℝ) * Real.log (N : ℝ) :=
      (div_lt_iff₀ hlogN_pos).mp hgt
    linarith
  -- Step 2: apply `mellin_ge_of_delta` with `δ = 1 / (N * log N)`
  set δ : ℝ := 1 / ((N : ℝ) * Real.log (N : ℝ))
  have hδ : 0 < δ := by positivity
  have hlb := mellin_ge_of_delta M (le_refl 1) (by omega) (by omega) hkmin hkne hδ
  have hlcm_pos : (0 : ℝ) < Nat.lcmUpto k := by exact_mod_cast Nat.lcmUpto_pos k
  have hc1_pos : (0 : ℝ) < ((2 * N).choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc2_pos : (0 : ℝ) < ((2 * N + k - 1).choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hlhs_pos : 0 < (k.factorial : ℝ) * δ ^ k * Real.exp (-(N * (N + 1) : ℝ) * δ) /
      ((Nat.lcmUpto k : ℝ) * (2 * N + 1 : ℝ) ^ 2 *
        ((2 * N).choose (k - 1) : ℝ) * ((2 * N + k - 1).choose (k - 1) : ℝ)) := by positivity
  have hlog := Real.log_le_log hlhs_pos hlb
  rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at hlog
  push_cast at hlog
  set u : ℝ := 1000 * (N : ℝ) / Real.log (N : ℝ)
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ 8 * Real.exp 1 * (N : ℝ) := by
    simp only [u]; rw [div_le_iff₀ hlogN_pos]
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h8e : (16 : ℝ) ≤ 8 * Real.exp 1 := by linarith
    have h1 : 1000 * (N : ℝ) ≤ 16 * (N : ℝ) * Real.log (N : ℝ) := by nlinarith
    have h2 : 16 * (N : ℝ) * Real.log (N : ℝ) ≤ 8 * Real.exp 1 * (N : ℝ) * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8e hNpos.le) hlogN_pos.le
    linarith
  have hk_log_bd : (k : ℝ) * Real.log (8 * Real.exp 1 * (N : ℝ) / (k : ℝ)) ≤
      2 * u * Real.log (Real.log (N : ℝ)) := by
    have h1 := mul_log_div_le_of_le hkpos hk_ub hu_le
    have hratio : 8 * Real.exp 1 * (N : ℝ) / u ≤ Real.log (N : ℝ) := by
      simp only [u]
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      field_simp [hNpos.ne', hlogN_pos.ne']
      nlinarith
    have hlr : Real.log (8 * Real.exp 1 * (N : ℝ) / u) ≤ Real.log (Real.log (N : ℝ)) :=
      Real.log_le_log (by positivity) hratio
    nlinarith
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hk_half : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
    have : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * (k - 1))
    linarith
  have hkm1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ k)
  have hc_bd : Real.log ((2 * N).choose (k - 1) : ℝ) +
      Real.log ((2 * N + k - 1).choose (k - 1) : ℝ) ≤
      2 * (k : ℝ) * Real.log (8 * Real.exp 1 * (N : ℝ) / (k : ℝ)) := by
    have hLpos : 0 ≤ Real.log (8 * Real.exp 1 * (N : ℝ) / (k : ℝ)) := by
      apply Real.log_nonneg; rw [one_le_div hkpos]
      have : (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * N)
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hc1 : Real.log ((2 * N).choose (k - 1) : ℝ) ≤
        (k : ℝ) * Real.log (8 * Real.exp 1 * (N : ℝ) / (k : ℝ)) := by
      have hb := choose_le_exp_mul_div_pow (a := 2 * N) (b := k - 1) (by omega) (by omega)
      have h1 := Real.log_le_log hc1_pos hb; rw [Real.log_pow] at h1
      have hbase : Real.exp 1 * ((2 * N : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) ≤
          8 * Real.exp 1 * (N : ℝ) / (k : ℝ) := by
        push_cast; rw [div_le_div_iff₀ hkm1_pos hkpos]
        have hmul : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by linarith
        calc Real.exp 1 * (2 * (N : ℝ)) * (k : ℝ)
            ≤ Real.exp 1 * (2 * (N : ℝ)) * (2 * ((k - 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
          _ ≤ 8 * Real.exp 1 * (N : ℝ) * ((k - 1 : ℕ) : ℝ) := by
              have : 0 ≤ Real.exp 1 * (N : ℝ) * ((k - 1 : ℕ) : ℝ) := by positivity
              linarith
      have hnn1 : 0 ≤ Real.log (Real.exp 1 * ((2 * N : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
        apply Real.log_nonneg; rw [one_le_div hkm1_pos]
        have hle1 : ((k - 1 : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ 2 * N)
        nlinarith [he2]
      have hlog_le : Real.log (Real.exp 1 * ((2 * N : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤
          Real.log (8 * Real.exp 1 * (N : ℝ) / (k : ℝ)) :=
        Real.log_le_log (div_pos (mul_pos (Real.exp_pos 1) (by exact_mod_cast (by omega : 0 < 2 * N))) hkm1_pos) hbase
      exact h1.trans (mul_le_mul hkm1_le hlog_le hnn1 hkpos.le)
    have hc2 : Real.log ((2 * N + k - 1).choose (k - 1) : ℝ) ≤
        (k : ℝ) * Real.log (8 * Real.exp 1 * (N : ℝ) / (k : ℝ)) := by
      have hk1' : 1 ≤ k - 1 := by omega
      have hkba : k - 1 ≤ 2 * N + k - 1 := by omega
      have hb := choose_le_exp_mul_div_pow hk1' hkba
      have h1 := Real.log_le_log hc2_pos hb; rw [Real.log_pow] at h1
      have ha_le : ((2 * N + k - 1 : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
        exact_mod_cast (by omega : 2 * N + k - 1 ≤ 4 * N)
      have hbase : Real.exp 1 * ((2 * N + k - 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) ≤
          8 * Real.exp 1 * (N : ℝ) / (k : ℝ) := by
        calc _ ≤ Real.exp 1 * (4 * (N : ℝ)) / ((k : ℝ) / 2) :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ha_le (Real.exp_pos 1).le)
                  (by positivity) hk_half
          _ = 8 * Real.exp 1 * (N : ℝ) / (k : ℝ) := by ring
      have hnn2 : 0 ≤ Real.log (Real.exp 1 * ((2 * N + k - 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
        apply Real.log_nonneg; rw [one_le_div hkm1_pos]
        have hle2 : ((k - 1 : ℕ) : ℝ) ≤ ((2 * N + k - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k - 1 ≤ 2 * N + k - 1)
        calc ((k - 1 : ℕ) : ℝ)
            = 1 * ((k - 1 : ℕ) : ℝ) := (one_mul _).symm
          _ ≤ Real.exp 1 * ((2 * N + k - 1 : ℕ) : ℝ) :=
              mul_le_mul (by linarith [he2]) hle2 (Nat.cast_nonneg _) (by positivity)
      have hlog_le : Real.log (Real.exp 1 * ((2 * N + k - 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤
          Real.log (8 * Real.exp 1 * (N : ℝ) / (k : ℝ)) :=
        Real.log_le_log (div_pos (mul_pos (Real.exp_pos 1) (by exact_mod_cast (by omega : 0 < 2 * N + k - 1))) hkm1_pos) hbase
      exact h1.trans (mul_le_mul hkm1_le hlog_le hnn2 hkpos.le)
    linarith
  have hfac_d : -(Real.log (k.factorial : ℝ) + (k : ℝ) * Real.log δ) ≤
      (k : ℝ) + (k : ℝ) * Real.log (8 * Real.exp 1 * (N : ℝ) / (k : ℝ)) +
      (k : ℝ) * Real.log (Real.log (N : ℝ)) := by
    have hfg := log_factorial_ge k (by omega)
    have hld : Real.log δ = -Real.log (N : ℝ) - Real.log (Real.log (N : ℝ)) := by
      simp only [δ]; rw [one_div, Real.log_inv, Real.log_mul hNpos.ne' hlogN_pos.ne']; ring
    have hlnk : Real.log (N : ℝ) - Real.log (k : ℝ) ≤
        Real.log (8 * Real.exp 1 * (N : ℝ) / (k : ℝ)) := by
      rw [← Real.log_div hNpos.ne' hkpos.ne']
      apply Real.log_le_log (by positivity)
      exact div_le_div_of_nonneg_right (by nlinarith [Real.add_one_le_exp (1 : ℝ)]) hkpos.le
    rw [hld]; nlinarith
  have hlcm : Real.log (Nat.lcmUpto k : ℝ) ≤ 5 * (k : ℝ) := log_lcmUpto_le_five_mul k
  have hlog2N1 : 2 * Real.log (2 * (N : ℝ) + 1) ≤ 4 * Real.log (N : ℝ) := by
    have hle : 2 * (N : ℝ) + 1 ≤ (N : ℝ) ^ 2 := by
      have h3 : (3 : ℝ) ≤ (N : ℝ) := by
        by_contra hlt
        have hlt2 : (N : ℝ) < 3 := lt_of_not_ge hlt
        have := Real.log_le_sub_one_of_pos hNpos
        linarith
      nlinarith
    calc 2 * Real.log (2 * (N : ℝ) + 1) ≤ 2 * Real.log ((N : ℝ) ^ 2) := by gcongr
      _ = 4 * Real.log (N : ℝ) := by rw [Real.log_pow]; push_cast; ring
  have hlogN_le_u : Real.log (N : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) := by
    rw [le_div_iff₀ hlogN_pos]
    have hsq := log_le_sqrt hNpos
    have : Real.log (N : ℝ) ^ 2 ≤ √(N : ℝ) ^ 2 :=
      pow_le_pow_left₀ hlogN_pos.le hsq 2
    rwa [Real.sq_sqrt hNpos.le, sq] at this
  have hNδ : (N : ℝ) * ((N : ℝ) + 1) * δ ≤ 2 * (N : ℝ) / Real.log (N : ℝ) := by
    simp only [δ]
    have h1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
      have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN_ge2
      linarith
    calc (N : ℝ) * ((N : ℝ) + 1) * (1 / ((N : ℝ) * Real.log (N : ℝ)))
        = ((N : ℝ) + 1) / Real.log (N : ℝ) := by field_simp [hNpos.ne', hlogN_pos.ne']
      _ ≤ 2 * (N : ℝ) / Real.log (N : ℝ) := by gcongr
  have hneg_log : -Real.log (absMellin M 1) ≤
      25000 * ((N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) := by
    have hstep1 : -Real.log (absMellin M 1) ≤
        4 * Real.log (N : ℝ) + 2 * (N : ℝ) / Real.log (N : ℝ) +
        6 * (k : ℝ) + (k : ℝ) * Real.log (Real.log (N : ℝ)) +
        3 * (k : ℝ) * Real.log (8 * Real.exp 1 * (N : ℝ) / (k : ℝ)) := by linarith
    have hu_eq : u = 1000 * ((N : ℝ) / Real.log (N : ℝ)) := by simp only [u]; ring
    have hterm_eq : (N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) =
        ((N : ℝ) / Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ)) := by ring
    have hq_nn : 0 ≤ (N : ℝ) / Real.log (N : ℝ) := div_nonneg hNpos.le hlogN_pos.le
    have hq_le : (N : ℝ) / Real.log (N : ℝ) ≤
        ((N : ℝ) / Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ)) := by
      calc (N : ℝ) / Real.log (N : ℝ) = ((N : ℝ) / Real.log (N : ℝ)) * 1 := (mul_one _).symm
        _ ≤ ((N : ℝ) / Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hloglogN_ge1 hq_nn
    have hk_ll : (k : ℝ) * Real.log (Real.log (N : ℝ)) ≤
        u * Real.log (Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hk_ub (by linarith)
    rw [hterm_eq]
    have h2u : 2 * (N : ℝ) / Real.log (N : ℝ) = 2 * ((N : ℝ) / Real.log (N : ℝ)) := by ring
    have hu_ll : u * Real.log (Real.log (N : ℝ)) =
        1000 * (((N : ℝ) / Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ))) := by
      rw [hu_eq]; ring
    linarith [hstep1, hlogN_le_u, hk_ub, hk_ll, hk_log_bd, hu_eq, hq_le, h2u, hu_ll]
  have hMpos : 0 < absMellin M 1 := lt_of_lt_of_le hlhs_pos hlb
  have hlog_ge : -25000 * ((N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) ≤
      Real.log (absMellin M 1) := by linarith
  calc Real.exp (-25000 * ((N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)))
      ≤ Real.exp (Real.log (absMellin M 1)) := Real.exp_le_exp.mpr hlog_ge
    _ = absMellin M 1 := Real.exp_log hMpos

/-- Signed corollary of Theorem 1.2 when `R` does not change sign on `(0, ∞)`. -/
theorem integer_grid_signed_lower_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
    ∀ (M : MatrixData N), mass M ≠ 0 →
    (∀ p : ℕ, p.Prime → p ≤ N → logCoeff M 1 p = 0) →
    ((∀ x : ℝ, 0 < x → 0 ≤ ratFun M x) ∨ (∀ x : ℝ, 0 < x → ratFun M x ≤ 0)) →
    Real.exp (-C * ((N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ))) ≤
      |signedMellin M 1| := by
  rcases integer_grid_mellin_lower_bound with ⟨C, hC, N₀, hthm⟩
  refine ⟨C, hC, N₀, fun N hN M hQ hB hsign => ?_⟩
  rw [abs_signedMellin_eq_absMellin M (le_refl 1) hsign]
  exact hthm N hN M hQ hB

/-! ### Part 6: Theorem 1.3 (Surviving logarithms on fractional grids) -/

set_option maxHeartbeats 800000 in
/-- **Theorem 1.3**: Under complementary residue symmetry `Complementary M h` with `1 ≤ h ≤ N`,
`Q ≠ 0`, and `M_h ≤ exp(-η * N)`, at least `c * N / log N` primes `p ∈ (α * N, β * N]`
with `p ∤ h` satisfy `B_p ≠ 0`. -/
theorem fractional_grid_surviving_logs (η : ℝ) (hη : 0 < η) :
    ∃ α β c : ℝ, 0 < α ∧ α < β ∧ β < 1 ∧ 0 < c ∧ ∃ N₀ : ℕ,
    ∀ (N h : ℕ), N₀ ≤ N → 1 ≤ h → h ≤ N →
    ∀ (M : MatrixData N), Complementary M h → mass M ≠ 0 →
    absMellin M h ≤ Real.exp (-η * (N : ℝ)) →
    c * ((N : ℝ) / Real.log (N : ℝ)) ≤
      (((Nat.primesLE ⌊β * (N : ℝ)⌋₊).filter
        (fun p : ℕ => α * (N : ℝ) < (p : ℝ) ∧ ¬ p ∣ h ∧ logCoeff M h p ≠ 0)).card : ℝ) := by
  set κ : ℝ := min (1 / 2) ((η / 140) ^ 2)
  have hκ_pos : 0 < κ := lt_min (by norm_num) (pow_pos (by positivity) 2)
  have hκ_le : κ ≤ 1 / 2 := min_le_left _ _
  have hsqrtκ : √κ ≤ η / 140 := by
    calc √κ ≤ √((η / 140) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
      _ = η / 140 := Real.sqrt_sq (by positivity)
  set β : ℝ := κ / 4
  have hβ_pos : 0 < β := by positivity
  have hβ_lt1 : β < 1 := by simp only [β]; linarith
  set α : ℝ := β * Real.exp (-(22 + 36 / κ))
  have hα_pos : 0 < α := by positivity
  have hα_lt_β : α < β := by
    have hpos36 : 0 < 36 / κ := by positivity
    have hlt1 : Real.exp (-(22 + 36 / κ)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  set N₀ : ℕ := max (⌈(2 / α) ^ 2⌉₊) (⌈(60 / η) ^ 2⌉₊)
  refine ⟨α, β, α, hα_pos, hα_lt_β, hβ_lt1, hα_pos, N₀,
    fun N h hN hh1 hhN M hcomp hQ hMh => ?_⟩
  have hN_ge_α : (2 / α) ^ 2 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_left _ _) hN))
  have hN_ge_η : (60 / η) ^ 2 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hN))
  have hsqrtN_ge_α : 2 / α ≤ √(N : ℝ) := by
    rw [show 2 / α = √((2 / α) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt hN_ge_α
  have hsqrtN_ge_η : 60 / η ≤ √(N : ℝ) := by
    rw [show 60 / η = √((60 / η) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt hN_ge_η
  have hαN_ge_sqrt : √(N : ℝ) ≤ α * (N : ℝ) := by
    have hsq : √(N : ℝ) * √(N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
    have h2 : 2 ≤ α * √(N : ℝ) := by
      have := (div_le_iff₀ hα_pos).mp hsqrtN_ge_α; linarith
    nlinarith [Real.sqrt_nonneg (N : ℝ)]
  have hαN_ge2 : 2 ≤ α * (N : ℝ) := by
    have h1 : 1 ≤ √(N : ℝ) := by
      have : 2 < 2 / α := by
        rw [lt_div_iff₀ hα_pos]; linarith
      linarith
    have hsq : √(N : ℝ) * √(N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
    have h2 : 2 ≤ α * √(N : ℝ) := by
      have := (div_le_iff₀ hα_pos).mp hsqrtN_ge_α; linarith
    nlinarith
  have hN_ge2 : 2 ≤ N := by
    have : (2 : ℝ) < (N : ℝ) := by nlinarith
    exact_mod_cast this.le
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hQ_ge1 : (1 : ℝ) ≤ |(mass M : ℝ)| := by
    have h1 : (1 : ℕ) ≤ (mass M).natAbs := Int.natAbs_pos.mpr hQ
    have hz : ((mass M).natAbs : ℝ) = |(mass M : ℝ)| := by simp [Int.cast_abs]
    rw [← hz]; exact_mod_cast h1
  have hlogQ_le : Real.log |(mass M : ℝ)| ≤ 18 * (N : ℝ) := by
    have hab := abs_mass_le_exp_mul_mellin M hN_ge2 hh1
    have hM1 : absMellin M h ≤ 1 := hMh.trans (Real.exp_le_one_iff.mpr (by nlinarith))
    have hle : |(mass M : ℝ)| ≤ Real.exp (18 * (N : ℝ)) := by nlinarith [Real.exp_pos (18 * (N : ℝ))]
    calc Real.log |(mass M : ℝ)| ≤ Real.log (Real.exp (18 * (N : ℝ))) :=
            Real.log_le_log (by linarith) hle
      _ = 18 * (N : ℝ) := Real.log_exp _
  rcases exists_minimal_moment M hQ with ⟨k, hk2, hkN, hkne, hkmin⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  -- Step 1: force `k ≥ κ * N`
  have hk_lb : κ * (N : ℝ) ≤ (k : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hneg := neg_log_mellin_le M hN_ge2 hh1 hk2 hkN hkmin hkne
    have hMh_pos : 0 < absMellin M h := by
      have h1 := abs_mass_le_exp_mul_mellin M hN_ge2 hh1
      have h2 : (0 : ℝ) < |(mass M : ℝ)| := by linarith
      nlinarith [Real.exp_pos (18 * (N : ℝ))]
    have hlogM_le : η * (N : ℝ) ≤ -Real.log (absMellin M h) := by
      have := Real.log_le_log hMh_pos hMh; rw [Real.log_exp] at this; linarith
    have hu_le : κ * (N : ℝ) ≤ 4 * Real.exp 1 * (N : ℝ) := by
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
    have hkL : (k : ℝ) * Real.log (4 * Real.exp 1 * (N : ℝ) / (k : ℝ)) ≤
        κ * (N : ℝ) * (Real.log (4 * Real.exp 1 / κ) + 1) := by
      have := mul_log_div_le_of_le hkpos hlt.le hu_le
      rwa [show 4 * Real.exp 1 * (N : ℝ) / (κ * (N : ℝ)) = 4 * Real.exp 1 / κ by
        field_simp [hNpos.ne', hκ_pos.ne']] at this
    have hlogκ : κ * (Real.log (4 * Real.exp 1 / κ) + 1) ≤ η / 28 := by
      have hsq := log_le_sqrt (by positivity : 0 < 4 * Real.exp 1 / κ)
      have h4e : √(4 * Real.exp 1) ≤ 4 := by
        have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
        calc √(4 * Real.exp 1) ≤ √16 := Real.sqrt_le_sqrt (by linarith)
          _ = 4 := by norm_num
      have hsq_eq : κ * √(4 * Real.exp 1 / κ) = √(4 * Real.exp 1) * √κ := by
        rw [Real.sqrt_div (by positivity)]
        have : √κ * √κ = κ := Real.mul_self_sqrt hκ_pos.le
        field_simp [(Real.sqrt_pos.mpr hκ_pos).ne']
        nlinarith [this]
      have hκ_le_sq : κ ≤ √κ := by
        have hle1 : √κ ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
        calc κ = √κ * √κ := (Real.mul_self_sqrt hκ_pos.le).symm
          _ ≤ 1 * √κ := mul_le_mul_of_nonneg_right hle1 (Real.sqrt_nonneg κ)
          _ = √κ := one_mul _
      calc κ * (Real.log (4 * Real.exp 1 / κ) + 1)
          ≤ κ * (√(4 * Real.exp 1 / κ) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith [hsq]) hκ_pos.le
        _ = √(4 * Real.exp 1) * √κ + κ := by rw [mul_add, mul_one, hsq_eq]
        _ ≤ 5 * √κ := by
              have h1 := mul_le_mul_of_nonneg_right h4e (Real.sqrt_nonneg κ)
              linarith
        _ ≤ η / 28 := by linarith
    have hlog2N_lt : 14 * Real.log (2 * (N : ℝ)) < η * (N : ℝ) / 2 := by
      have h1 : Real.log (2 * (N : ℝ)) ≤ √(2 * (N : ℝ)) := log_le_sqrt (by positivity)
      have h2 : √(2 * (N : ℝ)) ≤ 2 * √(N : ℝ) := by
        rw [Real.sqrt_mul (by norm_num)]
        have hsq2 : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        exact mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg (N : ℝ))
      have h3 : 60 * √(N : ℝ) ≤ η * (N : ℝ) := by
        have hsq : √(N : ℝ) * √(N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
        have h60 : 60 ≤ η * √(N : ℝ) := by
          have := (div_le_iff₀ hη).mp hsqrtN_ge_η; linarith
        calc 60 * √(N : ℝ) ≤ (η * √(N : ℝ)) * √(N : ℝ) :=
              mul_le_mul_of_nonneg_right h60 (Real.sqrt_nonneg (N : ℝ))
          _ = η * (√(N : ℝ) * √(N : ℝ)) := by ring
          _ = η * (N : ℝ) := by rw [hsq]
      have hsqpos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hNpos
      linarith
    have h2 : 14 * ((k : ℝ) * Real.log (4 * Real.exp 1 * (N : ℝ) / (k : ℝ))) ≤ η * (N : ℝ) / 2 := by
      calc 14 * ((k : ℝ) * Real.log (4 * Real.exp 1 * (N : ℝ) / (k : ℝ)))
          ≤ 14 * (κ * (N : ℝ) * (Real.log (4 * Real.exp 1 / κ) + 1)) := by gcongr
        _ = 14 * (κ * (Real.log (4 * Real.exp 1 / κ) + 1)) * (N : ℝ) := by ring
        _ ≤ 14 * (η / 28) * (N : ℝ) := by gcongr
        _ = η * (N : ℝ) / 2 := by ring
    linarith
  -- Step 2: partition primes in `(α N, β N]`
  set S := (Nat.primesLE ⌊β * (N : ℝ)⌋₊).filter (fun p : ℕ => α * (N : ℝ) < (p : ℝ))
  set S_dvd := S.filter (fun p : ℕ => p ∣ h)
  set S_zero := S.filter (fun p : ℕ => ¬ p ∣ h ∧ logCoeff M h p = 0)
  set S_good := S.filter (fun p : ℕ => ¬ p ∣ h ∧ logCoeff M h p ≠ 0)
  have hS_part : ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) =
      (∑ p ∈ S_dvd, Real.log (p : ℝ) / (p : ℝ)) +
      (∑ p ∈ S_zero, Real.log (p : ℝ) / (p : ℝ)) +
      (∑ p ∈ S_good, Real.log (p : ℝ) / (p : ℝ)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not S (fun p : ℕ => p ∣ h)
      (fun p : ℕ => Real.log (p : ℝ) / (p : ℝ))).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (S.filter (fun p : ℕ => ¬ p ∣ h))
      (fun p : ℕ => logCoeff M h p = 0)
      (fun p : ℕ => Real.log (p : ℝ) / (p : ℝ))).symm
    have hfz : (S.filter (fun p : ℕ => ¬ p ∣ h)).filter (fun p : ℕ => logCoeff M h p = 0) = S_zero := by
      ext p; simp [S_zero, and_assoc]
    have hfg : (S.filter (fun p : ℕ => ¬ p ∣ h)).filter (fun p : ℕ => ¬ logCoeff M h p = 0) = S_good := by
      ext p; simp [S_good, and_assoc]
    rw [hfz, hfg] at h2
    rw [h1, show S.filter (fun p : ℕ => p ∣ h) = S_dvd from rfl, h2, add_assoc]
  -- Lower bound on `∑_{p ∈ S} log p / p`
  have hS_lb : 2 + 36 / κ ≤ ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) := by
    have hβN_ge2 : 2 ≤ β * (N : ℝ) := by
      linarith [mul_le_mul_of_nonneg_right hα_lt_β.le hNpos.le]
    have hmβ := abs_sum_log_div_prime_sub_log_real hβN_ge2
    have hmα := abs_sum_log_div_prime_sub_log_real hαN_ge2
    have hsub : Nat.primesLE ⌊α * (N : ℝ)⌋₊ ⊆ Nat.primesLE ⌊β * (N : ℝ)⌋₊ := by
      intro p hp
      rcases Nat.mem_primesLE.mp hp with ⟨hle, hpr⟩
      exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.floor_mono (by nlinarith)), hpr⟩
    have hsdiff : S = Nat.primesLE ⌊β * (N : ℝ)⌋₊ \ Nat.primesLE ⌊α * (N : ℝ)⌋₊ := by
      ext p; simp only [S, mem_filter, mem_sdiff, Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨hle, hpr⟩, hpgt⟩
        refine ⟨⟨hle, hpr⟩, fun ⟨hf, _⟩ => ?_⟩
        have : (p : ℝ) ≤ α * (N : ℝ) :=
          (by exact_mod_cast hf : (p : ℝ) ≤ ⌊α * (N : ℝ)⌋₊).trans (Nat.floor_le (by positivity))
        linarith
      · rintro ⟨⟨hle, hpr⟩, hnot⟩
        refine ⟨⟨hle, hpr⟩, ?_⟩
        by_contra hle'; push Not at hle'
        exact hnot ⟨(Nat.le_floor_iff (by positivity)).mpr hle', hpr⟩
    have hsum_eq : ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) =
        (∑ p ∈ Nat.primesLE ⌊β * (N : ℝ)⌋₊, Real.log (p : ℝ) / (p : ℝ)) -
        (∑ p ∈ Nat.primesLE ⌊α * (N : ℝ)⌋₊, Real.log (p : ℝ) / (p : ℝ)) := by
      rw [hsdiff, Finset.sum_sdiff_eq_sub hsub]
    have hlog_diff : Real.log (β * (N : ℝ)) - Real.log (α * (N : ℝ)) = 22 + 36 / κ := by
      rw [← Real.log_div (by positivity) (by positivity)]
      rw [show β * (N : ℝ) / (α * (N : ℝ)) = Real.exp (22 + 36 / κ) by
        simp only [α]; field_simp [hβ_pos.ne', hNpos.ne']
        rw [← Real.exp_add]; simp]
      exact Real.log_exp _
    rw [abs_le] at hmβ hmα
    linarith
  -- Upper bound on `S_dvd`
  have hdvd_ub : ∑ p ∈ S_dvd, Real.log (p : ℝ) / (p : ℝ) ≤ 1 := by
    have hβN_nn : 0 ≤ β * (N : ℝ) := mul_nonneg hβ_pos.le hNpos.le
    have hβN_leN : β * (N : ℝ) ≤ (N : ℝ) := by
      calc β * (N : ℝ) ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hβ_lt1.le hNpos.le
        _ = (N : ℝ) := one_mul _
    have hsub : S_dvd ⊆ (Nat.primesLE N).filter (fun p : ℕ => √(N : ℝ) < (p : ℝ) ∧ p ∣ h) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpS, hpd⟩
      rcases mem_filter.mp hpS with ⟨hpL, hpgt⟩
      rcases Nat.mem_primesLE.mp hpL with ⟨hle, hpr⟩
      have hpr_le_floor : (p : ℝ) ≤ (⌊β * (N : ℝ)⌋₊ : ℝ) := by exact_mod_cast hle
      have hfloor_le : (⌊β * (N : ℝ)⌋₊ : ℝ) ≤ β * (N : ℝ) := Nat.floor_le hβN_nn
      have hleN : p ≤ N := by exact_mod_cast (hpr_le_floor.trans (hfloor_le.trans hβN_leN))
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hleN, hpr⟩, lt_of_le_of_lt hαN_ge_sqrt hpgt, hpd⟩
    calc ∑ p ∈ S_dvd, Real.log (p : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Nat.primesLE N).filter (fun p : ℕ => √(N : ℝ) < (p : ℝ) ∧ p ∣ h),
            Real.log (p : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
            have hpr : p.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
            exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) (Nat.cast_nonneg p)
      _ ≤ Real.log (N : ℝ) / √(N : ℝ) := sum_log_div_prime_dvd_le (by omega) hh1 hhN
      _ ≤ 1 := (div_le_one (Real.sqrt_pos.mpr hNpos)).mpr (log_le_sqrt hNpos)
  -- Upper bound on `S_zero`
  have hzero_ub : ∑ p ∈ S_zero, Real.log (p : ℝ) / (p : ℝ) ≤ 36 / κ := by
    have hdvd_S : ∀ p ∈ S_zero, (p : ℤ) ^ (k / p - 1) ∣ mass M := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpS, hp_ndvd, hBp⟩
      rcases mem_filter.mp hpS with ⟨_, hpgt⟩
      have hpr : p.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hpS).1).2
      have hpN : N < p ^ 2 := by
        have hsq : √(N : ℝ) < (p : ℝ) := lt_of_le_of_lt hαN_ge_sqrt hpgt
        have : (N : ℝ) < (p : ℝ) ^ 2 := by
          have := pow_lt_pow_left₀ hsq (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
          rwa [Real.sq_sqrt hNpos.le] at this
        exact_mod_cast this
      have hcong := fractional_grid_congruence M hh1 hpr hpN hp_ndvd hcomp hkmin
      rw [hBp, mul_zero, sub_zero] at hcong
      exact MemLocPow.int_dvd_of_memLocPow hpr hcong
    have hsum_Q := sum_val_mul_log_le_log_abs hQ S_zero (fun p => k / p - 1)
      (fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp (mem_filter.mp hp).1).1).2) hdvd_S
    have hsum_lb : κ * (N : ℝ) / 2 * ∑ p ∈ S_zero, Real.log (p : ℝ) / (p : ℝ) ≤
        ∑ p ∈ S_zero, ((k / p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpS := (mem_filter.mp hp).1
      have hpr : p.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hpS).1).2
      have hple : (p : ℝ) ≤ β * (N : ℝ) :=
        (by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hpS).1).1 : (p : ℝ) ≤ ⌊β * (N : ℝ)⌋₊).trans
          (Nat.floor_le (by positivity))
      have hpp : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      have hkp4 : 4 * (p : ℝ) ≤ (k : ℝ) := by
        have : 4 * β = κ := by simp only [β]; ring
        nlinarith
      have hq4 : 4 ≤ k / p := (Nat.le_div_iff_mul_le hpr.pos).mpr (by exact_mod_cast hkp4)
      have hlt : k < p * (k / p + 1) := by
        have := Nat.div_add_mod k p
        have := Nat.mod_lt k hpr.pos
        nlinarith
      have hreal : κ * (N : ℝ) / (2 * (p : ℝ)) ≤ ((k / p - 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : (k : ℝ) ≤ (p : ℝ) * (((k / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt.le
        have h2 : (4 : ℝ) ≤ ((k / p : ℕ) : ℝ) := by exact_mod_cast hq4
        have h3 : ((k / p - 1 : ℕ) : ℝ) = ((k / p : ℕ) : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k / p)]; simp
        rw [h3]; nlinarith
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      calc κ * (N : ℝ) / 2 * (Real.log (p : ℝ) / (p : ℝ))
          = (κ * (N : ℝ) / (2 * (p : ℝ))) * Real.log (p : ℝ) := by ring
        _ ≤ ((k / p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right hreal hlogp
    have hcomb : κ * (N : ℝ) / 2 * ∑ p ∈ S_zero, Real.log (p : ℝ) / (p : ℝ) ≤ 18 * (N : ℝ) :=
      (hsum_lb.trans hsum_Q).trans hlogQ_le
    rw [le_div_iff₀ hκ_pos]
    nlinarith
  -- Step 3: conclude cardinality lower bound on `S_good`
  have hgood_lb : 1 ≤ ∑ p ∈ S_good, Real.log (p : ℝ) / (p : ℝ) := by linarith
  have hgood_ub : ∑ p ∈ S_good, Real.log (p : ℝ) / (p : ℝ) ≤
      (S_good.card : ℝ) * (Real.log (N : ℝ) / (α * (N : ℝ))) := by
    calc ∑ p ∈ S_good, Real.log (p : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ S_good, Real.log (N : ℝ) / (α * (N : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpS := (mem_filter.mp hp).1
          have hpgt : α * (N : ℝ) < (p : ℝ) := (mem_filter.mp hpS).2
          have hple : (p : ℝ) ≤ (N : ℝ) :=
            (by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hpS).1).1 : (p : ℝ) ≤ ⌊β * (N : ℝ)⌋₊).trans
              ((Nat.floor_le (by positivity)).trans (by nlinarith))
          have hpr : p.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hpS).1).2
          exact div_le_div₀ hlogN_pos.le
            (Real.log_le_log (by exact_mod_cast hpr.pos) hple) (by positivity) hpgt.le
      _ = (S_good.card : ℝ) * (Real.log (N : ℝ) / (α * (N : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : α * ((N : ℝ) / Real.log (N : ℝ)) ≤ (S_good.card : ℝ) := by
    have h1 : 1 ≤ (S_good.card : ℝ) * (Real.log (N : ℝ) / (α * (N : ℝ))) := hgood_lb.trans hgood_ub
    calc α * ((N : ℝ) / Real.log (N : ℝ))
        = 1 * (α * (N : ℝ) / Real.log (N : ℝ)) := by ring
      _ ≤ (S_good.card : ℝ) * (Real.log (N : ℝ) / (α * (N : ℝ))) * (α * (N : ℝ) / Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (S_good.card : ℝ) := by field_simp [hα_pos.ne', hNpos.ne', hlogN_pos.ne']
  have hS_good_eq : S_good = (Nat.primesLE ⌊β * (N : ℝ)⌋₊).filter
      (fun p : ℕ => α * (N : ℝ) < (p : ℝ) ∧ ¬ p ∣ h ∧ logCoeff M h p ≠ 0) := by
    ext p; simp only [S_good, S, mem_filter, and_assoc]
  rwa [← hS_good_eq]

/-- Signed corollary of Theorem 1.3 when `R` does not change sign on `(0, ∞)`. -/
theorem fractional_grid_signed_surviving_logs (η : ℝ) (hη : 0 < η) :
    ∃ α β c : ℝ, 0 < α ∧ α < β ∧ β < 1 ∧ 0 < c ∧ ∃ N₀ : ℕ,
    ∀ (N h : ℕ), N₀ ≤ N → 1 ≤ h → h ≤ N →
    ∀ (M : MatrixData N), Complementary M h → mass M ≠ 0 →
    ((∀ x : ℝ, 0 < x → 0 ≤ ratFun M x) ∨ (∀ x : ℝ, 0 < x → ratFun M x ≤ 0)) →
    |signedMellin M h| ≤ Real.exp (-η * (N : ℝ)) →
    c * ((N : ℝ) / Real.log (N : ℝ)) ≤
      (((Nat.primesLE ⌊β * (N : ℝ)⌋₊).filter
        (fun p : ℕ => α * (N : ℝ) < (p : ℝ) ∧ ¬ p ∣ h ∧ logCoeff M h p ≠ 0)).card : ℝ) := by
  rcases fractional_grid_surviving_logs η hη with ⟨α, β, c, hα, hαβ, hβ1, hc, N₀, hthm⟩
  refine ⟨α, β, c, hα, hαβ, hβ1, hc, N₀, fun N h hN hh1 hhN M hcomp hQ hsign hIh => ?_⟩
  rw [abs_signedMellin_eq_absMellin M hh1 hsign] at hIh
  exact hthm N h hN hh1 hhN M hcomp hQ hIh

end MellinBarriers
