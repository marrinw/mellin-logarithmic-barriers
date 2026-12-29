import Mathlib

/-!
# Shifted Legendre polynomials and coefficient bound

Defines the shifted Legendre polynomials on `[0, 1]`,
`P_j(z) = ∑_{l=0}^j (-1)^{j-l} C(j, l) C(j+l, l) z^l`,
and proves:
- Rodrigues formula `j! * P_j = derivative^[j] (X^j * (X - 1)^j)`
- Orthogonality and L² norm `∫_0^1 P_j(z)^2 dz = 1 / (2j + 1)`
- Pointwise bound `|P_j(z)| ≤ 1` on `[0, 1]` via the ODE energy function
- Coefficient bound: for `deg V ≤ n` and `l ≤ n`,
  `|V.coeff l| ≤ (n + 1)^2 * C(n, l) * C(n + l, l) * ∫_0^1 |V(z)| dz`
- Pointwise bound for `|z| ≤ 1`: `|V(z)| ≤ (n + 1)^2 * 8^n * ∫_0^1 |V(x)| dx`.
-/

open Finset BigOperators Real Polynomial MeasureTheory

namespace MellinBarriers

/-- Shifted Legendre polynomial on `[0, 1]`. -/
noncomputable def shiftedLegendre (j : ℕ) : Polynomial ℝ :=
  ∑ l ∈ range (j + 1),
    C ((-1 : ℝ) ^ (j - l) * (j.choose l : ℝ) * ((j + l).choose l : ℝ)) * X ^ l

lemma coeff_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (l : ℕ) :
    (∑ i ∈ s, f i).coeff l = ∑ i ∈ s, (f i).coeff l :=
  map_sum (Polynomial.lcoeff ℝ l) f s

lemma shiftedLegendre_coeff (j l : ℕ) :
    (shiftedLegendre j).coeff l =
      if l ≤ j then (-1 : ℝ) ^ (j - l) * (j.choose l : ℝ) * ((j + l).choose l : ℝ) else 0 := by
  unfold shiftedLegendre
  rw [coeff_finset_sum']
  by_cases hlj : l ≤ j
  · rw [if_pos hlj, Finset.sum_eq_single l]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · intro k _ hkl
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hkl), mul_zero]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  · rw [if_neg hlj]
    refine sum_eq_zero fun k hk => ?_
    have : k ≠ l := by have := mem_range.mp hk; omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm this), mul_zero]

lemma shiftedLegendre_natDegree (j : ℕ) : (shiftedLegendre j).natDegree = j := by
  have hle : (shiftedLegendre j).natDegree ≤ j := by
    unfold shiftedLegendre
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun l hl => ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by
      rw [Polynomial.natDegree_X_pow]; have := mem_range.mp hl; omega)
  have hcoeff : (shiftedLegendre j).coeff j ≠ 0 := by
    rw [shiftedLegendre_coeff j j, if_pos le_rfl]
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact_mod_cast (Nat.choose_pos (by omega : j ≤ j + j)).ne'
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff)

/-- Rodrigues formula: `j! * P_j = derivative^[j] (X^j * (X - 1)^j)`. -/
lemma shiftedLegendre_rodrigues (j : ℕ) :
    C (j.factorial : ℝ) * shiftedLegendre j = derivative^[j] (X ^ j * (X - 1) ^ j) := by
  have hpow : X ^ j * (X - 1) ^ j =
      ∑ l ∈ range (j + 1), C ((-1 : ℝ) ^ (j - l) * (j.choose l : ℝ)) * X ^ (j + l) := by
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [neg_eq_neg_one_mul, mul_pow, show (-1 : Polynomial ℝ) = C (-1 : ℝ) by simp]
    rw [one_pow, mul_one, ← C_pow]
    have hnat : ((j.choose l : ℕ) : Polynomial ℝ) = C ((j.choose l : ℕ) : ℝ) := by simp
    rw [hnat, C_mul, pow_add]
    ring
  rw [hpow]
  have hiter_sum : ∀ (n : ℕ) (s : Finset ℕ) (f : ℕ → Polynomial ℝ),
      derivative^[n] (∑ l ∈ s, f l) = ∑ l ∈ s, derivative^[n] (f l) := by
    intro n s f
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, derivative_sum]
  have hiter_mon : ∀ (n : ℕ) (c : ℝ) (m : ℕ),
      derivative^[n] (C c * X ^ m) = C (c * (Nat.descFactorial m n : ℝ)) * X ^ (m - n) := by
    intro n c m
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_X_pow]
      by_cases hnm : n < m
      · rw [show m - n - 1 = m - (n + 1) by omega, Nat.descFactorial_succ, Nat.cast_mul]
        simp only [← mul_assoc, ← C_mul, ← map_natCast (C : ℝ →+* Polynomial ℝ)]
        congr 2; ring
      · have hsub : m - n = 0 := by omega
        have hsub' : m - (n + 1) = 0 := by omega
        have hlt : m < n + 1 := by omega
        rw [hsub, hsub', Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
        simp
  rw [hiter_sum]
  unfold shiftedLegendre
  rw [Finset.mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [hiter_mon, Nat.add_sub_cancel_left]
  have hdesc : (Nat.descFactorial (j + l) j : ℝ) = (j.factorial : ℝ) * ((j + l).choose l : ℝ) := by
    rw [← Nat.choose_symm_add, Nat.choose_eq_descFactorial_div_factorial]
    have hne : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    have hdvd : j.factorial ∣ (j + l).descFactorial j := Nat.factorial_dvd_descFactorial _ _
    rw [Nat.cast_div hdvd hne]
    field_simp [hne]
  rw [hdesc, ← mul_assoc, ← C_mul]
  congr 2; ring

/-- Key ODE for shifted Legendre polynomials: `(z(1-z) P_j')' + j(j+1) P_j = 0`. -/
lemma shiftedLegendre_ode (j : ℕ) :
    (X * (1 - X) * (shiftedLegendre j).derivative).derivative +
      C ((j * (j + 1) : ℕ) : ℝ) * shiftedLegendre j = 0 := by
  ext l
  simp only [coeff_add, coeff_derivative, coeff_C_mul, coeff_zero]
  have hmul : (X * (1 - X) * (shiftedLegendre j).derivative).coeff (l + 1) =
      (shiftedLegendre j).derivative.coeff l -
        (if l = 0 then 0 else (shiftedLegendre j).derivative.coeff (l - 1)) := by
    have heq : X * (1 - X) * (shiftedLegendre j).derivative =
        X * (shiftedLegendre j).derivative - X * (X * (shiftedLegendre j).derivative) := by ring
    rw [heq, coeff_sub, coeff_X_mul]
    cases l with
    | zero => simp [coeff_X_mul_zero]
    | succ l' => simp [coeff_X_mul]
  rw [hmul]
  simp only [coeff_derivative]
  by_cases hl : l ≤ j
  · rw [shiftedLegendre_coeff j l, if_pos hl]
    by_cases hlj : l = j
    · subst hlj
      rw [shiftedLegendre_coeff l (l + 1), if_neg (by omega)]
      cases l with
      | zero => simp [shiftedLegendre_coeff]
      | succ j' =>
        simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, zero_mul, zero_sub]
        rw [shiftedLegendre_coeff (j' + 1) (j' + 1), if_pos le_rfl]
        push_cast; ring
    · have hl1 : l + 1 ≤ j := by omega
      rw [shiftedLegendre_coeff j (l + 1), if_pos hl1]
      cases l with
      | zero =>
        simp only [ite_true, Nat.zero_sub, Nat.cast_zero, sub_zero, Nat.zero_add,
          Nat.cast_one, mul_one, Nat.sub_zero, Nat.choose_zero_right]
        have hj1 : 1 ≤ j := by omega
        have hc1 : (j.choose 1 : ℝ) = j := by exact_mod_cast Nat.choose_one_right j
        have hc2 : ((j + 1).choose 1 : ℝ) = j + 1 := by exact_mod_cast Nat.choose_one_right (j + 1)
        rw [hc1, hc2, show j = (j - 1) + 1 by omega, pow_succ]
        push_cast; ring
      | succ l' =>
        have hch1 : ((j.choose (l' + 2) : ℕ) : ℝ) * ((l' + 2 : ℕ) : ℝ) =
            ((j.choose (l' + 1) : ℕ) : ℝ) * ((j - (l' + 1) : ℕ) : ℝ) := by
          exact_mod_cast (by
            have := Nat.choose_succ_right_eq j (l' + 1)
            simpa [mul_comm] using this)
        have hch2 : (((j + (l' + 2)).choose (l' + 2) : ℕ) : ℝ) * ((l' + 2 : ℕ) : ℝ) =
            (((j + (l' + 1)).choose (l' + 1) : ℕ) : ℝ) * ((j + (l' + 2) : ℕ) : ℝ) := by
          have := (Nat.add_one_mul_choose_eq (j + (l' + 1)) (l' + 1)).symm
          exact_mod_cast (by simpa [Nat.add_assoc, mul_comm] using this)
        have hpow : (-1 : ℝ) ^ (j - (l' + 1)) = -((-1 : ℝ) ^ (j - (l' + 2))) := by
          rw [show j - (l' + 1) = j - (l' + 2) + 1 by omega, pow_succ]; ring
        have hs1 : ((j - (l' + 1) : ℕ) : ℝ) = (j : ℝ) - ((l' : ℝ) + 1) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hprod :
            (j.choose (l' + 2) : ℝ) * ((j + (l' + 2)).choose (l' + 2) : ℝ) * ((l' + 2 : ℕ) : ℝ) ^ 2 =
            (j.choose (l' + 1) : ℝ) * ((j + (l' + 1)).choose (l' + 1) : ℝ) *
              ((j : ℝ) - ((l' : ℝ) + 1)) * ((j : ℝ) + ((l' : ℝ) + 2)) := by
          calc (j.choose (l' + 2) : ℝ) * ((j + (l' + 2)).choose (l' + 2) : ℝ) * ((l' + 2 : ℕ) : ℝ) ^ 2
              = ((j.choose (l' + 2) : ℝ) * ((l' + 2 : ℕ) : ℝ)) *
                (((j + (l' + 2)).choose (l' + 2) : ℝ) * ((l' + 2 : ℕ) : ℝ)) := by ring
            _ = ((j.choose (l' + 1) : ℝ) * ((j - (l' + 1) : ℕ) : ℝ)) *
                (((j + (l' + 1)).choose (l' + 1) : ℝ) * ((j + (l' + 2) : ℕ) : ℝ)) := by
                rw [hch1, hch2]
            _ = _ := by rw [hs1]; push_cast; ring
        simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
        rw [shiftedLegendre_coeff j (l' + 1), if_pos hl, hpow]
        have hstep : l' + 1 + 1 = l' + 2 := by omega
        rw [hstep]
        push_cast at hprod ⊢
        rw [show (l' : ℝ) + 1 + 1 = (l' : ℝ) + 2 by ring]
        calc ((-1 : ℝ) ^ (j - (l' + 2)) * (j.choose (l' + 2) : ℝ) * ((j + (l' + 2)).choose (l' + 2) : ℝ) *
                ((l' : ℝ) + 2) -
              -((-1 : ℝ) ^ (j - (l' + 2))) * (j.choose (l' + 1) : ℝ) * ((j + (l' + 1)).choose (l' + 1) : ℝ) *
                ((l' : ℝ) + 1)) * ((l' : ℝ) + 2) +
              (j : ℝ) * ((j : ℝ) + 1) *
                (-((-1 : ℝ) ^ (j - (l' + 2))) * (j.choose (l' + 1) : ℝ) * ((j + (l' + 1)).choose (l' + 1) : ℝ))
            = (-1 : ℝ) ^ (j - (l' + 2)) *
              ((j.choose (l' + 2) : ℝ) * ((j + (l' + 2)).choose (l' + 2) : ℝ) * ((l' : ℝ) + 2) ^ 2 -
               (j.choose (l' + 1) : ℝ) * ((j + (l' + 1)).choose (l' + 1) : ℝ) *
                 ((j : ℝ) - ((l' : ℝ) + 1)) * ((j : ℝ) + ((l' : ℝ) + 2))) := by ring
          _ = 0 := by rw [sub_eq_zero.mpr hprod, mul_zero]
  · rw [shiftedLegendre_coeff j l, if_neg hl,
        shiftedLegendre_coeff j (l + 1), if_neg (by omega)]
    cases l with
    | zero => omega
    | succ l' =>
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, zero_mul, mul_zero, add_zero, sub_eq_zero]
      rw [shiftedLegendre_coeff j (l' + 1), if_neg hl]
      ring

/-- Endpoint value `P_j(0) = (-1)^j`. -/
lemma shiftedLegendre_eval_zero (j : ℕ) : (shiftedLegendre j).eval 0 = (-1 : ℝ) ^ j := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, shiftedLegendre_coeff j 0]
  simp

/-- Endpoint value `P_j(1) = 1`, via symmetry `P_j(1 - X) = (-1)^j P_j(X)` from Rodrigues. -/
lemma shiftedLegendre_eval_one (j : ℕ) : (shiftedLegendre j).eval 1 = 1 := by
  have hsym : (shiftedLegendre j).comp (1 - X) = C ((-1 : ℝ) ^ j) * shiftedLegendre j := by
    have hcomp_deriv : ∀ (n : ℕ) (p : Polynomial ℝ),
        (derivative^[n] p).comp (1 - X) = C ((-1 : ℝ) ^ n) * derivative^[n] (p.comp (1 - X)) := by
      intro n p
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hd : (derivative (derivative^[n] p)).comp (1 - X) =
            -(derivative ((derivative^[n] p).comp (1 - X))) := by
          have := derivative_comp (derivative^[n] p) (1 - X)
          simp only [derivative_sub, derivative_one, derivative_X, zero_sub] at this
          rw [this]; ring
        rw [hd, ih, derivative_C_mul, pow_succ, C_mul, map_neg, map_one]
        ring
    have hf : ((X : Polynomial ℝ) ^ j * (X - (1 : Polynomial ℝ)) ^ j).comp ((1 : Polynomial ℝ) - X) =
        X ^ j * (X - 1) ^ j := by
      have hsub : ((X - (1 : Polynomial ℝ)).comp ((1 : Polynomial ℝ) - X)) = (-1 : Polynomial ℝ) * X := by
        rw [sub_comp, X_comp, one_comp]; ring
      have hx : ((X : Polynomial ℝ).comp ((1 : Polynomial ℝ) - X)) = (-1 : Polynomial ℝ) * (X - 1) := by
        rw [X_comp]; ring
      rw [mul_comp, pow_comp, pow_comp, hsub, hx, mul_pow, mul_pow]
      have hsign : (-1 : Polynomial ℝ) ^ j * (-1 : Polynomial ℝ) ^ j = 1 := by
        rw [← mul_pow]; norm_num
      calc (-1 : Polynomial ℝ) ^ j * (X - 1) ^ j * ((-1 : Polynomial ℝ) ^ j * X ^ j)
          = ((-1 : Polynomial ℝ) ^ j * (-1 : Polynomial ℝ) ^ j) * (X ^ j * (X - 1) ^ j) := by ring
        _ = X ^ j * (X - 1) ^ j := by rw [hsign, one_mul]
    have h1 := congrArg (fun p : Polynomial ℝ => p.comp (1 - X)) (shiftedLegendre_rodrigues j)
    rw [mul_comp, C_comp, hcomp_deriv, hf, ← shiftedLegendre_rodrigues j] at h1
    have hfac : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    have h2 : C (j.factorial : ℝ) * (shiftedLegendre j).comp (1 - X) =
        C (j.factorial : ℝ) * (C ((-1 : ℝ) ^ j) * shiftedLegendre j) := by
      rw [h1]; ring
    ext l
    have hl := congrArg (fun p : Polynomial ℝ => p.coeff l) h2
    simp only [coeff_C_mul] at hl ⊢
    exact mul_left_cancel₀ hfac hl
  have h1 := congrArg (fun p : Polynomial ℝ => p.eval 0) hsym
  rw [eval_comp, eval_sub, eval_one, eval_X, sub_zero, eval_mul, eval_C, shiftedLegendre_eval_zero] at h1
  rw [h1, ← pow_add, show j + j = 2 * j by ring, pow_mul]; norm_num

/-- Pointwise bound `|P_j(z)| ≤ 1` on `[0, 1]` via the ODE energy function. -/
theorem abs_shiftedLegendre_le_one (j : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    |(shiftedLegendre j).eval z| ≤ 1 := by
  by_cases hj0 : j = 0
  · subst hj0; simp [shiftedLegendre]
  have hjpos : (0 : ℝ) < (j * (j + 1) : ℕ) := by
    exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero hj0) (Nat.succ_pos j)
  set P := shiftedLegendre j
  let E : ℝ → ℝ := fun x =>
    (P.eval x) ^ 2 + (x * (1 - x) / ((j * (j + 1) : ℕ) : ℝ)) * (P.derivative.eval x) ^ 2
  have hE_deriv : ∀ x : ℝ, HasDerivAt E
      (((2 * x - 1) / ((j * (j + 1) : ℕ) : ℝ)) * (P.derivative.eval x) ^ 2) x := by
    intro x
    have hP : HasDerivAt (fun t => P.eval t) (P.derivative.eval x) x := P.hasDerivAt x
    have hP' : HasDerivAt (fun t => P.derivative.eval t) (P.derivative.derivative.eval x) x :=
      P.derivative.hasDerivAt x
    have hq : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * x) x := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) x :=
        (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      have h2 := (hasDerivAt_id x).mul h1
      have hfun : (fun t : ℝ => t * (1 - t)) = (id * fun t : ℝ => 1 - t) := by funext t; rfl
      rw [hfun]
      convert h2 using 1; change 1 - 2 * x = 1 * (1 - x) + x * (0 - 1); ring
    have hE := (hP.pow 2).add ((hq.div_const ((j * (j + 1) : ℕ) : ℝ)).mul (hP'.pow 2))
    convert hE using 1
    have hode := congrArg (fun p : Polynomial ℝ => p.eval x) (shiftedLegendre_ode j)
    have hode' :
        (1 - 2 * x) * P.derivative.eval x + x * (1 - x) * P.derivative.derivative.eval x +
          ((j * (j + 1) : ℕ) : ℝ) * P.eval x = 0 := by
      change (derivative (X * (1 - X) * P.derivative) + C ((j * (j + 1) : ℕ) : ℝ) * P).eval x = 0 at hode
      have hd : derivative (X * (1 - X) * P.derivative) =
          (1 - 2 * X) * P.derivative + X * (1 - X) * P.derivative.derivative := by
        rw [derivative_mul, derivative_mul, derivative_sub, derivative_one, derivative_X]
        ring
      rw [hd] at hode
      simp only [eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C, eval_ofNat] at hode
      linarith [hode]
    have hne : ((j * (j + 1) : ℕ) : ℝ) ≠ 0 := hjpos.ne'
    have hprod : 2 * P.eval x * P.derivative.eval x +
        ((1 - 2 * x) / ((j * (j + 1) : ℕ) : ℝ) * (P.derivative.eval x) ^ 2 +
          x * (1 - x) / ((j * (j + 1) : ℕ) : ℝ) * (2 * P.derivative.eval x * P.derivative.derivative.eval x)) =
        (2 * x - 1) / ((j * (j + 1) : ℕ) : ℝ) * (P.derivative.eval x) ^ 2 := by
      field_simp [hne]
      have hmul := congrArg (2 * P.derivative.eval x * ·) hode'
      linarith [hmul]
    dsimp only [Pi.pow_apply]
    simpa [Nat.cast_ofNat] using hprod.symm
  have hE0 : E 0 = 1 := by
    simp only [E, P, shiftedLegendre_eval_zero, zero_mul, zero_div, add_zero]
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hE1 : E 1 = 1 := by
    simp [E, P, shiftedLegendre_eval_one]
  have hEle : E z ≤ 1 := by
    by_cases hh : z ≤ 1 / 2
    · have hanti : AntitoneOn E (Set.Icc 0 (1 / 2)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
        · exact (fun x _ => (hE_deriv x).continuousAt.continuousWithinAt)
        · exact (fun x _ => (hE_deriv x).differentiableAt.differentiableWithinAt)
        · intro x hx
          rw [(hE_deriv x).deriv]
          have hx' : x ≤ 1 / 2 := (interior_subset hx).2
          have : 2 * x - 1 ≤ 0 := by linarith
          exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg this hjpos.le) (sq_nonneg _)
      calc E z ≤ E 0 := hanti ⟨le_rfl, by norm_num⟩ ⟨hz.1, hh⟩ hz.1
        _ = 1 := hE0
    · push Not at hh
      have hmono : MonotoneOn E (Set.Icc (1 / 2) 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2) 1)
        · exact (fun x _ => (hE_deriv x).continuousAt.continuousWithinAt)
        · exact (fun x _ => (hE_deriv x).differentiableAt.differentiableWithinAt)
        · intro x hx
          rw [(hE_deriv x).deriv]
          have hx' : 1 / 2 ≤ x := (interior_subset hx).1
          have : 0 ≤ 2 * x - 1 := by linarith
          exact mul_nonneg (div_nonneg this hjpos.le) (sq_nonneg _)
      calc E z ≤ E 1 := hmono ⟨hh.le, hz.2⟩ ⟨by norm_num, le_rfl⟩ hz.2
        _ = 1 := hE1
  have hsq : (P.eval z) ^ 2 ≤ 1 := by
    have hnonneg : 0 ≤ (z * (1 - z) / ((j * (j + 1) : ℕ) : ℝ)) * (P.derivative.eval z) ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg hz.1 (by linarith [hz.2])) hjpos.le) (sq_nonneg _)
    linarith [hEle]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Integration-by-parts helper for polynomial products on `[0, 1]`. -/
lemma integral_ibp_zero_one (p q : Polynomial ℝ) (hp0 : p.eval 0 = 0) (hp1 : p.eval 1 = 0) :
    ∫ x in (0 : ℝ)..1, p.derivative.eval x * q.eval x =
      -∫ x in (0 : ℝ)..1, p.eval x * q.derivative.eval x := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x => p.eval x) (v := fun x => q.eval x)
    (u' := fun x => p.derivative.eval x) (v' := fun x => q.derivative.eval x)
    (a := 0) (b := 1)
    (fun x _ => p.hasDerivAt x)
    (fun x _ => q.hasDerivAt x)
    (p.derivative.continuous.intervalIntegrable _ _)
    (q.derivative.continuous.intervalIntegrable _ _)
  simp only [hp0, hp1, zero_mul, sub_zero] at h
  linarith

/-- Iterated IBP against `X^j * (X - 1)^j`. -/
lemma integral_rodrigues_mul (j : ℕ) (q : Polynomial ℝ) :
    ∫ x in (0 : ℝ)..1,
      (derivative^[j] ((X : Polynomial ℝ) ^ j * (X - (1 : Polynomial ℝ)) ^ j)).eval x * q.eval x =
      (-1 : ℝ) ^ j * ∫ x in (0 : ℝ)..1,
        ((X : Polynomial ℝ) ^ j * (X - (1 : Polynomial ℝ)) ^ j).eval x *
          (derivative^[j] q).eval x := by
  have hgen : ∀ (k : ℕ) (p r : Polynomial ℝ), k ≤ j →
      (∀ t < k, (derivative^[t] p).eval 0 = 0 ∧ (derivative^[t] p).eval 1 = 0) →
      ∫ x in (0 : ℝ)..1, (derivative^[k] p).eval x * r.eval x =
        (-1 : ℝ) ^ k * ∫ x in (0 : ℝ)..1, p.eval x * (derivative^[k] r).eval x := by
    intro k
    induction k with
    | zero => intro p r _ _; simp
    | succ k ih =>
      intro p r hkj hzero
      rw [Function.iterate_succ_apply']
      have hz := hzero k (by omega)
      rw [integral_ibp_zero_one (derivative^[k] p) r hz.1 hz.2]
      have hih := ih p r.derivative (by omega) (fun t ht => hzero t (by omega))
      rw [hih, ← Function.iterate_succ_apply, pow_succ]
      ring
  refine hgen j (X ^ j * (X - 1) ^ j) q le_rfl ?_
  intro t htj
  have hdvd : ∀ (s : ℕ) (b : Polynomial ℝ),
      s ≤ j → X ^ (j - s) ∣ derivative^[s] (X ^ j * b) := by
    intro s b
    induction s with
    | zero => intro _; exact dvd_mul_right _ _
    | succ s ihs =>
      intro hs
      rw [Function.iterate_succ_apply']
      rcases ihs (by omega) with ⟨c, hc⟩
      rw [hc, derivative_mul, derivative_X_pow]
      refine dvd_add ?_ ?_
      · rw [show j - s - 1 = j - (s + 1) by omega]
        exact ⟨C ((j - s : ℕ) : ℝ) * c, by ring⟩
      · exact dvd_trans (pow_dvd_pow X (by omega : j - (s + 1) ≤ j - s)) (dvd_mul_right _ _)
  have hdvd1 : ∀ (s : ℕ) (a : Polynomial ℝ),
      s ≤ j → (X - 1) ^ (j - s) ∣ derivative^[s] ((X - 1) ^ j * a) := by
    intro s a
    induction s with
    | zero => intro _; exact dvd_mul_right _ _
    | succ s ihs =>
      intro hs
      rw [Function.iterate_succ_apply']
      rcases ihs (by omega) with ⟨c, hc⟩
      rw [hc, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_one, sub_zero, mul_one]
      refine dvd_add ?_ ?_
      · rw [show j - s - 1 = j - (s + 1) by omega]
        exact ⟨C ((j - s : ℕ) : ℝ) * c, by ring⟩
      · exact dvd_trans (pow_dvd_pow (X - 1) (by omega : j - (s + 1) ≤ j - s)) (dvd_mul_right _ _)
  constructor
  · rcases hdvd t ((X - 1) ^ j) (by omega) with ⟨c, hc⟩
    rw [hc, eval_mul, eval_pow, eval_X, zero_pow (by omega), zero_mul]
  · rw [mul_comm (X ^ j) ((X - 1) ^ j)]
    rcases hdvd1 t (X ^ j) (by omega) with ⟨c, hc⟩
    rw [hc, eval_mul, eval_pow, eval_sub, eval_X, eval_one, sub_self, zero_pow (by omega), zero_mul]

/-- Orthogonality: `∫_0^1 P_j(x) * q(x) dx = 0` when `deg q < j`. -/
theorem integral_shiftedLegendre_mul_eq_zero {j : ℕ} {q : Polynomial ℝ} (hq : q.natDegree < j) :
    ∫ x in (0 : ℝ)..1, (shiftedLegendre j).eval x * q.eval x = 0 := by
  have hfac : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h := integral_rodrigues_mul j q
  have hzero : derivative^[j] q = 0 := by
    ext l
    rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < l + j), smul_zero]
  rw [hzero] at h
  simp only [eval_zero, mul_zero, intervalIntegral.integral_zero] at h
  rw [← shiftedLegendre_rodrigues j] at h
  simp_rw [eval_mul, eval_C, mul_assoc] at h
  rw [intervalIntegral.integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hfac

/-- Beta integral `∫_0^1 x^a (1 - x)^b dx = a! b! / (a + b + 1)!`. -/
lemma integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b =
      (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, Nat.add_zero]
    rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero]
    have hfac : ((a + 1).factorial : ℝ) = ((a + 1 : ℕ) : ℝ) * (a.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ a
    rw [hfac]
    have h1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : (a.factorial : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]
    push_cast; rfl
  | succ b ih =>
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun x => (1 - x) ^ (b + 1)) (v := fun x => x ^ (a + 1) / ((a + 1 : ℕ) : ℝ))
      (u' := fun x => -((b + 1 : ℕ) : ℝ) * (1 - x) ^ b) (v' := fun x => x ^ a)
      (a := 0) (b := 1)
      (fun x _ => by
        have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
          have := (hasDerivAt_id x).neg.const_add (1 : ℝ)
          simpa [sub_eq_add_neg] using this
        have h1 := hsub.pow (b + 1)
        convert h1 using 1; simp only [Nat.add_sub_cancel]; push_cast; ring)
      (fun x _ => by
        have h1 := (hasDerivAt_pow (a + 1) x).div_const ((a + 1 : ℕ) : ℝ)
        convert h1 using 1
        have hne : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel]
        field_simp [hne])
      ((by fun_prop : Continuous fun x : ℝ => -((b + 1 : ℕ) : ℝ) * (1 - x) ^ b).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ => x ^ a).intervalIntegrable _ _)
    simp only [sub_self, zero_pow (Nat.succ_ne_zero b), zero_mul, sub_zero,
      zero_pow (Nat.succ_ne_zero a), zero_div, mul_zero] at h
    have heq : ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ (b + 1) =
        ((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) * ∫ x in (0 : ℝ)..1, x ^ (a + 1) * (1 - x) ^ b := by
      rw [show (∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ (b + 1)) =
          ∫ x in (0 : ℝ)..1, (1 - x) ^ (b + 1) * x ^ a by congr 1; funext x; ring]
      rw [h]
      have : (∫ x in (0 : ℝ)..1, -((b + 1 : ℕ) : ℝ) * (1 - x) ^ b * (x ^ (a + 1) / ((a + 1 : ℕ) : ℝ))) =
          -(((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) * ∫ x in (0 : ℝ)..1, x ^ (a + 1) * (1 - x) ^ b) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
        congr 1; funext x; ring
      linarith [this]
    rw [heq, ih (a + 1), show a + 1 + b + 1 = a + (b + 1) + 1 by omega]
    have hfa : ((a + 1).factorial : ℝ) = ((a + 1 : ℕ) : ℝ) * (a.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ a
    have hfb : ((b + 1).factorial : ℝ) = ((b + 1 : ℕ) : ℝ) * (b.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ b
    rw [hfa, hfb]
    have h1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [h1]

/-- Squared `L²` norm: `∫_0^1 P_j(x)^2 dx = 1 / (2j + 1)`. -/
theorem integral_shiftedLegendre_sq (j : ℕ) :
    ∫ x in (0 : ℝ)..1, (shiftedLegendre j).eval x * (shiftedLegendre j).eval x =
      1 / (2 * j + 1 : ℝ) := by
  have hfac : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h := integral_rodrigues_mul j (shiftedLegendre j)
  have hdj : derivative^[j] (shiftedLegendre j) = C ((j.factorial : ℝ) * (shiftedLegendre j).coeff j) := by
    have hdeg := shiftedLegendre_natDegree j
    ext l
    rw [Polynomial.coeff_iterate_derivative]
    cases l with
    | zero => simp [hdeg, Polynomial.coeff_C, Nat.descFactorial_self, mul_comm]
    | succ l' =>
      simp only [Polynomial.coeff_C, Nat.succ_ne_zero, ite_false]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (shiftedLegendre j).natDegree < l' + 1 + j),
        smul_zero]
  have hlead : (shiftedLegendre j).coeff j = ((2 * j).choose j : ℝ) := by
    rw [shiftedLegendre_coeff j j, ite_eq_left le_rfl]
    simp [two_mul]
  rw [hdj, hlead] at h
  simp_rw [eval_C] at h
  rw [← shiftedLegendre_rodrigues j] at h
  simp_rw [eval_mul, eval_C, mul_assoc] at h
  rw [intervalIntegral.integral_const_mul] at h
  have hsym : ∫ x in (0 : ℝ)..1, ((X : Polynomial ℝ) ^ j * (X - (1 : Polynomial ℝ)) ^ j).eval x =
      (-1 : ℝ) ^ j * ∫ x in (0 : ℝ)..1, x ^ j * (1 - x) ^ j := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext x
    simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]
    rw [show x - 1 = -(1 - x) by ring, neg_pow]; ring
  have hpull :
      ∫ x in (0 : ℝ)..1,
        eval x ((X : Polynomial ℝ) ^ j) *
          (eval x (((X : Polynomial ℝ) - 1) ^ j) * ((j.factorial : ℝ) * ((2 * j).choose j : ℝ))) =
      ((j.factorial : ℝ) * ((2 * j).choose j : ℝ)) *
        ∫ x in (0 : ℝ)..1, eval x ((X : Polynomial ℝ) ^ j * ((X : Polynomial ℝ) - 1) ^ j) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext x; rw [eval_mul]; ring
  have h' : (j.factorial : ℝ) * ∫ x in (0 : ℝ)..1, (shiftedLegendre j).eval x * (shiftedLegendre j).eval x =
      (-1 : ℝ) ^ j * (((j.factorial : ℝ) * ((2 * j).choose j : ℝ)) *
        ∫ x in (0 : ℝ)..1, eval x ((X : Polynomial ℝ) ^ j * ((X : Polynomial ℝ) - 1) ^ j)) := by
    calc _ = (-1 : ℝ) ^ j * ∫ x in (0 : ℝ)..1,
              eval x ((X : Polynomial ℝ) ^ j) *
                (eval x (((X : Polynomial ℝ) - 1) ^ j) * ((j.factorial : ℝ) * ((2 * j).choose j : ℝ))) := h
      _ = _ := by rw [hpull]
  clear h; rename' h' => h
  rw [hsym, integral_pow_mul_one_sub_pow j j] at h
  have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
  have hch : ((2 * j).choose j : ℝ) * (j.factorial : ℝ) * (j.factorial : ℝ) = ((2 * j).factorial : ℝ) := by
    exact_mod_cast (by
      have := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
      simpa [two_mul] using this)
  have hf2 : ((2 * j + 1).factorial : ℝ) = ((2 * j + 1 : ℕ) : ℝ) * ((2 * j).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ (2 * j)
  rw [show j + j + 1 = 2 * j + 1 by omega, hf2] at h
  have hrhs : (-1 : ℝ) ^ j * ((j.factorial : ℝ) * ((2 * j).choose j : ℝ) *
      ((-1 : ℝ) ^ j * ((j.factorial * j.factorial : ℝ) / ((2 * j + 1 : ℕ) * ((2 * j).factorial : ℝ))))) =
      (j.factorial : ℝ) / (2 * j + 1 : ℝ) := by
    have h2j_ne : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
    have h2j1_ne : (2 * j + 1 : ℝ) ≠ 0 := by positivity
    calc (-1 : ℝ) ^ j * ((j.factorial : ℝ) * ((2 * j).choose j : ℝ) *
            ((-1 : ℝ) ^ j * ((j.factorial * j.factorial : ℝ) / ((2 * j + 1 : ℕ) * ((2 * j).factorial : ℝ)))))
        = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) * (j.factorial : ℝ) *
            (((2 * j).choose j : ℝ) * j.factorial * j.factorial) /
            ((2 * j + 1 : ℕ) * ((2 * j).factorial : ℝ)) := by ring
      _ = 1 * (j.factorial : ℝ) * ((2 * j).factorial : ℝ) /
            ((2 * j + 1 : ℝ) * ((2 * j).factorial : ℝ)) := by rw [hsign, hch]; push_cast; rfl
      _ = (j.factorial : ℝ) / (2 * j + 1 : ℝ) := by field_simp [h2j_ne, h2j1_ne]
  rw [hrhs] at h
  exact mul_left_cancel₀ hfac (by rw [h, mul_one_div])

/-- Orthogonality for distinct degrees. -/
lemma integral_shiftedLegendre_mul_ne {i j : ℕ} (hij : i ≠ j) :
    ∫ x in (0 : ℝ)..1, (shiftedLegendre i).eval x * (shiftedLegendre j).eval x = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [show (∫ x in (0 : ℝ)..1, (shiftedLegendre i).eval x * (shiftedLegendre j).eval x) =
        ∫ x in (0 : ℝ)..1, (shiftedLegendre j).eval x * (shiftedLegendre i).eval x by
      congr 1; funext x; ring]
    exact integral_shiftedLegendre_mul_eq_zero (by rw [shiftedLegendre_natDegree]; exact hlt)
  · exact integral_shiftedLegendre_mul_eq_zero (by rw [shiftedLegendre_natDegree]; exact hgt)

/-- Every polynomial of degree `≤ n` is a linear combination of `shiftedLegendre 0 .. n`. -/
lemma exists_shiftedLegendre_expansion (n : ℕ) (V : Polynomial ℝ) (hV : V.natDegree ≤ n) :
    V = ∑ j ∈ range (n + 1),
      C ((2 * j + 1 : ℝ) * ∫ x in (0 : ℝ)..1, V.eval x * (shiftedLegendre j).eval x) *
        shiftedLegendre j := by
  have hex : ∃ c : ℕ → ℝ, V = ∑ j ∈ range (n + 1), C (c j) * shiftedLegendre j := by
    induction n generalizing V with
    | zero =>
      refine ⟨fun _ => V.coeff 0, ?_⟩
      have h0 : V = C (V.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hV)
      have hP0 : shiftedLegendre 0 = 1 := by
        unfold shiftedLegendre; simp
      rw [range_one, sum_singleton, hP0, mul_one]; exact h0
    | succ n ih =>
      set a : ℝ := V.coeff (n + 1) / (shiftedLegendre (n + 1)).coeff (n + 1)
      have hlead : (shiftedLegendre (n + 1)).coeff (n + 1) ≠ 0 := by
        have hdeg := shiftedLegendre_natDegree (n + 1)
        intro hz
        have hlc : (shiftedLegendre (n + 1)).leadingCoeff = 0 := by
          rw [Polynomial.leadingCoeff, hdeg, hz]
        have hp0 : shiftedLegendre (n + 1) = 0 := Polynomial.leadingCoeff_eq_zero.mp hlc
        rw [hp0, Polynomial.natDegree_zero] at hdeg
        omega
      set W := V - C a * shiftedLegendre (n + 1)
      have hWdeg : W.natDegree ≤ n := by
        have hle : W.natDegree ≤ n + 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le hV
            ((Polynomial.natDegree_C_mul_le _ _).trans (by rw [shiftedLegendre_natDegree])))
        have hc : W.coeff (n + 1) = 0 := by
          simp [W, a, coeff_C_mul, div_mul_cancel₀ _ hlead]
        by_contra hgt; push Not at hgt
        have heq : W.natDegree = n + 1 := le_antisymm hle hgt
        have hlc : W.leadingCoeff = 0 := by
          change W.coeff W.natDegree = 0
          rw [heq, hc]
        have h0 : W = 0 := Polynomial.leadingCoeff_eq_zero.mp hlc
        rw [h0, Polynomial.natDegree_zero] at heq
        omega
      rcases ih W hWdeg with ⟨c, hc⟩
      refine ⟨fun j => if j = n + 1 then a else c j, ?_⟩
      rw [Finset.sum_range_succ]
      simp only [ite_true]
      have hsum_eq : ∑ j ∈ range (n + 1), C (if j = n + 1 then a else c j) * shiftedLegendre j = W := by
        rw [hc]
        refine sum_congr rfl fun j hj => ?_
        rw [if_neg (by have := mem_range.mp hj; omega)]
      rw [hsum_eq]; simp [W]
  rcases hex with ⟨c, hVc⟩
  have hc_eq : ∀ j ∈ range (n + 1),
      c j = (2 * j + 1 : ℝ) * ∫ x in (0 : ℝ)..1, V.eval x * (shiftedLegendre j).eval x := by
    intro j hj
    rw [hVc]
    have hev : ∀ x : ℝ, (∑ i ∈ range (n + 1), C (c i) * shiftedLegendre i).eval x * (shiftedLegendre j).eval x =
        ∑ i ∈ range (n + 1), c i * ((shiftedLegendre i).eval x * (shiftedLegendre j).eval x) := by
      intro x
      rw [show (∑ i ∈ range (n + 1), C (c i) * shiftedLegendre i).eval x =
          ∑ i ∈ range (n + 1), (C (c i) * shiftedLegendre i).eval x from
        map_sum (Polynomial.evalRingHom x) _ _, Finset.sum_mul]
      exact sum_congr rfl fun i _ => by rw [eval_mul, eval_C]; ring
    simp_rw [hev]
    have hsum_int : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ),
        (∀ i ∈ s, Continuous (f i)) →
        ∫ x in (0 : ℝ)..1, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in (0 : ℝ)..1, f i x := by
      intro s f hf
      have hcont : ∀ (t : Finset ℕ), (∀ i ∈ t, Continuous (f i)) → Continuous (fun x => ∑ i ∈ t, f i x) := by
        intro t ht
        classical
        induction t using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a t ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (ht a (mem_insert_self a t)).add (ih fun i hi => ht i (mem_insert_of_mem hi))
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [intervalIntegral.integral_add
          ((hf a (mem_insert_self a s)).intervalIntegrable _ _)
          ((hcont s fun i hi => hf i (mem_insert_of_mem hi)).intervalIntegrable _ _)]
        rw [ih fun i hi => hf i (mem_insert_of_mem hi)]
    rw [hsum_int (range (n + 1)) (fun i x => c i * ((shiftedLegendre i).eval x * (shiftedLegendre j).eval x))
      fun i _ => continuous_const.mul ((shiftedLegendre i).continuous.mul (shiftedLegendre j).continuous)]
    have hInt_eq : ∫ x in (0 : ℝ)..1, c j * ((shiftedLegendre j).eval x * (shiftedLegendre j).eval x) =
        c j * (1 / (2 * j + 1 : ℝ)) := by
      rw [intervalIntegral.integral_const_mul, integral_shiftedLegendre_sq]
    rw [Finset.sum_eq_single j]
    · rw [hInt_eq]
      have hpos : (2 * j + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
    · intro i _ hij
      rw [intervalIntegral.integral_const_mul, integral_shiftedLegendre_mul_ne hij, mul_zero]
    · intro h; exact absurd hj h
  conv_lhs => rw [hVc]
  exact sum_congr rfl fun j hj => by rw [hc_eq j hj]

/-- Shifted Legendre coefficient bound: for `deg V ≤ n` and `l ≤ n`,
`|V.coeff l| ≤ (n + 1)^2 * C(n, l) * C(n + l, l) * ∫_0^1 |V(x)| dx`. -/
theorem coeff_bound_legendre {n l : ℕ} (V : Polynomial ℝ) (hV : V.natDegree ≤ n) (hl : l ≤ n) :
    |V.coeff l| ≤
      ((n + 1 : ℕ) : ℝ) ^ 2 * (n.choose l : ℝ) * ((n + l).choose l : ℝ) *
        ∫ x in (0 : ℝ)..1, |V.eval x| := by
  have hexp := exists_shiftedLegendre_expansion n V hV
  have hInt_nonneg : 0 ≤ ∫ x in (0 : ℝ)..1, |V.eval x| :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ => abs_nonneg _
  have hc_bound : ∀ j : ℕ,
      |∫ x in (0 : ℝ)..1, V.eval x * (shiftedLegendre j).eval x| ≤
        ∫ x in (0 : ℝ)..1, |V.eval x| := by
    intro j
    calc |∫ x in (0 : ℝ)..1, V.eval x * (shiftedLegendre j).eval x|
        ≤ ∫ x in (0 : ℝ)..1, |V.eval x * (shiftedLegendre j).eval x| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ x in (0 : ℝ)..1, |V.eval x| := by
            refine intervalIntegral.integral_mono_on (by norm_num)
              ((V.continuous.mul (shiftedLegendre j).continuous).abs.intervalIntegrable _ _)
              (V.continuous.abs.intervalIntegrable _ _) ?_
            intro x hx
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (abs_shiftedLegendre_le_one j hx)
  conv_lhs => rw [hexp]
  rw [coeff_finset_sum']
  calc |∑ j ∈ range (n + 1),
          (C ((2 * j + 1 : ℝ) * ∫ x in (0 : ℝ)..1, V.eval x * (shiftedLegendre j).eval x) *
            shiftedLegendre j).coeff l|
      ≤ ∑ j ∈ range (n + 1),
          |(2 * j + 1 : ℝ) * (∫ x in (0 : ℝ)..1, V.eval x * (shiftedLegendre j).eval x) *
            (shiftedLegendre j).coeff l| := by
          calc |∑ j ∈ range (n + 1), _|
              ≤ ∑ j ∈ range (n + 1), |((C ((2 * j + 1 : ℝ) * ∫ x in (0 : ℝ)..1, V.eval x * (shiftedLegendre j).eval x) * shiftedLegendre j).coeff l)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ = _ := sum_congr rfl fun j _ => by rw [coeff_C_mul, mul_assoc]
    _ ≤ ∑ j ∈ range (n + 1),
          (2 * j + 1 : ℝ) * (n.choose l : ℝ) * ((n + l).choose l : ℝ) *
            ∫ x in (0 : ℝ)..1, |V.eval x| := by
          refine sum_le_sum fun j hj => ?_
          have hjn : j ≤ n := by have := mem_range.mp hj; omega
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * j + 1)]
          have hPc : |(shiftedLegendre j).coeff l| ≤ (n.choose l : ℝ) * ((n + l).choose l : ℝ) := by
            rw [shiftedLegendre_coeff]
            by_cases hlj : l ≤ j
            · rw [if_pos hlj, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                  abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
              exact mul_le_mul (by exact_mod_cast Nat.choose_le_choose l hjn)
                (by exact_mod_cast Nat.choose_le_choose l (by omega : j + l ≤ n + l))
                (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            · rw [if_neg hlj, abs_zero]; positivity
          calc (2 * j + 1 : ℝ) * |∫ x in (0 : ℝ)..1, V.eval x * (shiftedLegendre j).eval x| *
                |(shiftedLegendre j).coeff l|
              ≤ (2 * j + 1 : ℝ) * (∫ x in (0 : ℝ)..1, |V.eval x|) *
                  ((n.choose l : ℝ) * ((n + l).choose l : ℝ)) := by
                  gcongr
                  exact hc_bound j
            _ = (2 * j + 1 : ℝ) * (n.choose l : ℝ) * ((n + l).choose l : ℝ) *
                  ∫ x in (0 : ℝ)..1, |V.eval x| := by ring
    _ = (∑ j ∈ range (n + 1), (2 * j + 1 : ℝ)) *
          ((n.choose l : ℝ) * ((n + l).choose l : ℝ) * ∫ x in (0 : ℝ)..1, |V.eval x|) := by
          rw [Finset.sum_mul]
          exact sum_congr rfl fun j _ => by ring
    _ = ((n + 1 : ℕ) : ℝ) ^ 2 * (n.choose l : ℝ) * ((n + l).choose l : ℝ) *
          ∫ x in (0 : ℝ)..1, |V.eval x| := by
          have hsum_odd : ∀ m : ℕ, ∑ j ∈ range (m + 1), (2 * j + 1 : ℝ) = ((m + 1 : ℕ) : ℝ) ^ 2 := by
            intro m
            induction m with
            | zero => norm_num
            | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
          rw [hsum_odd n]; ring

/-- Pointwise bound on `|z| ≤ 1`: `|V(z)| ≤ (n + 1)^2 * 8^n * ∫_0^1 |V(x)| dx`. -/
theorem eval_bound_legendre_one {n : ℕ} (V : Polynomial ℝ) (hV : V.natDegree ≤ n)
    {z : ℝ} (hz : |z| ≤ 1) :
    |V.eval z| ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (8 : ℝ) ^ n * ∫ x in (0 : ℝ)..1, |V.eval x| := by
  have hInt_nonneg : 0 ≤ ∫ x in (0 : ℝ)..1, |V.eval x| :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ => abs_nonneg _
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hV)]
  calc |∑ l ∈ range (n + 1), V.coeff l * z ^ l|
      ≤ ∑ l ∈ range (n + 1), |V.coeff l| * |z| ^ l := by
          calc |∑ l ∈ range (n + 1), V.coeff l * z ^ l|
              ≤ ∑ l ∈ range (n + 1), |V.coeff l * z ^ l| := Finset.abs_sum_le_sum_abs _ _
            _ = _ := sum_congr rfl fun l _ => by rw [abs_mul, abs_pow]
    _ ≤ ∑ l ∈ range (n + 1),
          ((n + 1 : ℕ) : ℝ) ^ 2 * (n.choose l : ℝ) * ((n + l).choose l : ℝ) *
            ∫ x in (0 : ℝ)..1, |V.eval x| := by
          refine sum_le_sum fun l hl => ?_
          have hln : l ≤ n := by have := mem_range.mp hl; omega
          calc |V.coeff l| * |z| ^ l
              ≤ |V.coeff l| * 1 := by gcongr; exact pow_le_one₀ (abs_nonneg z) hz
            _ = |V.coeff l| := mul_one _
            _ ≤ _ := coeff_bound_legendre V hV hln
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (8 : ℝ) ^ n * ∫ x in (0 : ℝ)..1, |V.eval x| := by
          have hch : ∑ l ∈ range (n + 1), (n.choose l : ℝ) * ((n + l).choose l : ℝ) ≤ (8 : ℝ) ^ n := by
            calc ∑ l ∈ range (n + 1), (n.choose l : ℝ) * ((n + l).choose l : ℝ)
                ≤ ∑ l ∈ range (n + 1), (n.choose l : ℝ) * (4 : ℝ) ^ n := by
                    refine sum_le_sum fun l hl => ?_
                    gcongr
                    have hln : l ≤ n := by have := mem_range.mp hl; omega
                    have h2 : (n + l).choose l ≤ 2 ^ (n + l) := by
                      calc (n + l).choose l ≤ ∑ k ∈ range (n + l + 1), (n + l).choose k :=
                            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
                        _ = 2 ^ (n + l) := Nat.sum_range_choose (n + l)
                    have h3 : 2 ^ (n + l) ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
                    have h4 : 2 ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
                    exact_mod_cast h2.trans (h3.trans_eq h4)
              _ = (∑ l ∈ range (n + 1), (n.choose l : ℝ)) * (4 : ℝ) ^ n := (Finset.sum_mul ..).symm
              _ = (2 : ℝ) ^ n * (4 : ℝ) ^ n := by
                    congr 1; exact_mod_cast Nat.sum_range_choose n
              _ = (8 : ℝ) ^ n := by rw [← mul_pow]; norm_num
          calc ∑ l ∈ range (n + 1),
                  ((n + 1 : ℕ) : ℝ) ^ 2 * (n.choose l : ℝ) * ((n + l).choose l : ℝ) *
                    ∫ x in (0 : ℝ)..1, |V.eval x|
              = ((n + 1 : ℕ) : ℝ) ^ 2 *
                  (∑ l ∈ range (n + 1), (n.choose l : ℝ) * ((n + l).choose l : ℝ)) *
                  ∫ x in (0 : ℝ)..1, |V.eval x| := by
                  simp_rw [Finset.mul_sum, Finset.sum_mul]; refine sum_congr rfl fun l _ => by ring
            _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (8 : ℝ) ^ n * ∫ x in (0 : ℝ)..1, |V.eval x| := by
                  gcongr

end MellinBarriers
