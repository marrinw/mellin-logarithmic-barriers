import Mathlib
import MellinBarriers.Defs
import MellinBarriers.PrimeBounds

/-!
# Superexponential divisibility from corner zeros (Sondow vanishing)

Formalizes Section 3 of the merged paper (`sondow_vanishing.md`):
- Theorem `corner_zero_divisibility`: for `P = (1 - X₀)^a (1 - X₁)^b R ∈ ℤ[X₀, X₁]`
  of partial degree `≤ D` with `p^2 > D` (`p` prime),
  `Q - p * B_p ∈ p^(⌊a/p⌋ + ⌊b/p⌋) ℤ_(p)`.
- Corollary `total_order_divisibility`: total order `ν ≥ 1` at `(1, 1)` gives
  exponent `max 0 (⌊ν/p⌋ - 1)`.
- Theorem `sondow_symmetric_vanishing`: for `P = ∑_{n=M}^U d_n [X₀(1-X₀)X₁(1-X₁)]^n`,
  exact logarithmic cancellation forces `∏_{√(2U) < p ≤ M} p^(2⌊M/p⌋) ∣ Q`,
  and under `U ≤ C*M`, `|d_n| ≤ exp(c*M)` eventually forces `Q = 0`.
-/

open Finset BigOperators MvPolynomial

namespace MellinBarriers

/-- Convert a bivariate integer polynomial supported on `{0, ..., D}²` with `P(1,1) = 0`
to `MatrixData (D + 1)`. -/
noncomputable def polyToMatrix (P : MvPolynomial (Fin 2) ℤ) (D : ℕ)
    (hsupp : ∀ d ∈ P.support, d 0 ≤ D ∧ d 1 ≤ D)
    (hzero : MvPolynomial.eval (fun _ => (1 : ℤ)) P = 0) : MatrixData (D + 1) where
  c i j := P.coeff (Finsupp.single 0 i.val + Finsupp.single 1 j.val)
  sum_eq_zero := by
    have heval : MvPolynomial.eval (fun _ => (1 : ℤ)) P =
        ∑ d ∈ P.support, P.coeff d := by
      rw [MvPolynomial.eval_eq']
      refine sum_congr rfl fun d _ => by simp
    rw [heval] at hzero
    rw [← hzero]
    -- Bijection between `P.support` (subset of image) and `Fin (D+1) × Fin (D+1)`
    have hfin : ∑ i : Fin (D + 1), ∑ j : Fin (D + 1),
        P.coeff (Finsupp.single 0 i.val + Finsupp.single 1 j.val) =
        ∑ d ∈ (univ : Finset (Fin (D + 1) × Fin (D + 1))).image
          (fun ij : Fin (D + 1) × Fin (D + 1) => Finsupp.single 0 ij.1.val + Finsupp.single 1 ij.2.val),
          P.coeff d := by
      rw [Finset.sum_image (f := fun d : Fin 2 →₀ ℕ => P.coeff d)]
      · exact (Fintype.sum_prod_type (fun ij : Fin (D + 1) × Fin (D + 1) =>
          P.coeff (Finsupp.single 0 ij.1.val + Finsupp.single 1 ij.2.val))).symm
      · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          add_zero, zero_add] at h0 h1
        exact Prod.ext (Fin.ext h0) (Fin.ext h1)
    rw [hfin]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro d hd
      rcases hsupp d hd with ⟨h0, h1⟩
      rw [mem_image]
      refine ⟨(⟨d 0, by omega⟩, ⟨d 1, by omega⟩), mem_univ _, ?_⟩
      ext k; fin_cases k <;> simp [Finsupp.add_apply, Finsupp.single_apply]
    · intro d _ hd
      exact MvPolynomial.notMem_support_iff.mp hd

/-- `(1 - X)^p - (1 - X^p)` is divisible by `p` in `MvPolynomial (Fin 2) ℤ` for every prime `p`. -/
lemma prime_dvd_one_sub_X_pow (i : Fin 2) {p : ℕ} (hp : p.Prime) :
    ∃ E : MvPolynomial (Fin 2) ℤ,
      (1 - X i) ^ p = (1 - X i ^ p) + C (p : ℤ) * E := by
  haveI : Fact p.Prime := ⟨hp⟩
  let φ : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) (ZMod p) :=
    MvPolynomial.map (Int.castRingHom (ZMod p))
  have hmod : φ ((1 - X i) ^ p - (1 - X i ^ p)) = 0 := by
    simp only [map_sub, map_pow, map_one, show φ (X i) = X i from MvPolynomial.map_X _ i]
    rw [show (1 - X i : MvPolynomial (Fin 2) (ZMod p)) = 1 + (-X i) by ring, add_pow_char]
    by_cases hp2 : p = 2
    · subst hp2
      have hneg : (-1 : MvPolynomial (Fin 2) (ZMod 2)) = 1 := by
        rw [← map_one (C : ZMod 2 →+* MvPolynomial (Fin 2) (ZMod 2)), ← map_neg]
        congr 1
      have : (-X i : MvPolynomial (Fin 2) (ZMod 2)) = X i := by
        rw [neg_eq_neg_one_mul, hneg, one_mul]
      rw [this, show (1 - X i ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) = 1 + X i ^ 2 by
        rw [sub_eq_add_neg, neg_eq_neg_one_mul, hneg, one_mul]]
      ring
    · have hodd : Odd p := hp.odd_of_ne_two hp2
      rw [hodd.neg_pow]; ring
  set Q : MvPolynomial (Fin 2) ℤ := (1 - X i) ^ p - (1 - X i ^ p)
  have hdvd : ∀ d : Fin 2 →₀ ℕ, (p : ℤ) ∣ Q.coeff d := by
    intro d
    have hc : (φ Q).coeff d = 0 := by rw [hmod]; simp
    rw [MvPolynomial.coeff_map] at hc
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc
  refine ⟨∑ d ∈ Q.support, monomial d (Q.coeff d / (p : ℤ)), ?_⟩
  have hQeq : Q = C (p : ℤ) * ∑ d ∈ Q.support, monomial d (Q.coeff d / (p : ℤ)) := by
    conv_lhs => rw [Q.as_sum]
    rw [Finset.mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [C_mul_monomial, Int.mul_ediv_cancel' (hdvd d)]
  have : (1 - X i : MvPolynomial (Fin 2) ℤ) ^ p - (1 - X i ^ p) =
      C (p : ℤ) * ∑ d ∈ Q.support, monomial d (Q.coeff d / (p : ℤ)) := hQeq
  calc (1 - X i : MvPolynomial (Fin 2) ℤ) ^ p
      = (1 - X i ^ p) + ((1 - X i) ^ p - (1 - X i ^ p)) := by ring
    _ = (1 - X i ^ p) + C (p : ℤ) * ∑ d ∈ Q.support, monomial d (Q.coeff d / (p : ℤ)) := by rw [this]

/-- Inductive predicate: `P` is a `ℤ`-linear combination of `(1 - X₀)^i (1 - X₁)^j G`
with `i + j ≥ m`. -/
inductive HasCornerOrder : ℕ → MvPolynomial (Fin 2) ℤ → Prop
  | mono {m i j : ℕ} (hij : m ≤ i + j) (G : MvPolynomial (Fin 2) ℤ) :
      HasCornerOrder m ((1 - X 0) ^ i * (1 - X 1) ^ j * G)
  | add {m : ℕ} {P Q : MvPolynomial (Fin 2) ℤ} :
      HasCornerOrder m P → HasCornerOrder m Q → HasCornerOrder m (P + Q)
  | zero (m : ℕ) : HasCornerOrder m 0
  | neg {m : ℕ} {P : MvPolynomial (Fin 2) ℤ} :
      HasCornerOrder m P → HasCornerOrder m (-P)

lemma HasCornerOrder.eval_one_eq_zero {m : ℕ} (hm : 1 ≤ m) {P : MvPolynomial (Fin 2) ℤ}
    (hP : HasCornerOrder m P) : MvPolynomial.eval (fun _ => (1 : ℤ)) P = 0 := by
  induction hP with
  | mono hij G =>
    rename_i i j
    simp only [map_mul, map_pow, map_sub, map_one, eval_X, sub_self]
    by_cases hi : 1 ≤ i
    · rw [zero_pow (Nat.pos_iff_ne_zero.mp hi)]; ring
    · have hj : 1 ≤ j := by omega
      rw [zero_pow (Nat.pos_iff_ne_zero.mp hj)]; ring
  | add _ _ ih1 ih2 => rw [map_add, ih1, ih2, add_zero]
  | zero => simp
  | neg _ ih => rw [map_neg, ih, neg_zero]

/-- Differential operator `L = X₀ ∂₀ - X₁ ∂₁` on `MvPolynomial (Fin 2) ℤ`. -/
noncomputable def diffOp (P : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  X 0 * pderiv 0 P - X 1 * pderiv 1 P

lemma diffOp_monomial (d : Fin 2 →₀ ℕ) (c : ℤ) :
    diffOp (monomial d c) = C ((d 0 : ℤ) - (d 1 : ℤ)) * monomial d c := by
  unfold diffOp
  rw [pderiv_monomial, pderiv_monomial]
  have h0 : X (0 : Fin 2) * monomial (d - Finsupp.single 0 1) (c * (d 0 : ℤ)) =
      C (d 0 : ℤ) * monomial d c := by
    by_cases hd0 : d 0 = 0
    · simp [hd0]
    · rw [X, monomial_mul_monomial, C_mul_monomial]
      congr 1
      · congr 1; apply Finsupp.ext; intro k
        fin_cases k <;> simp [Finsupp.single_apply] <;> omega
      · ring
  have h1 : X (1 : Fin 2) * monomial (d - Finsupp.single 1 1) (c * (d 1 : ℤ)) =
      C (d 1 : ℤ) * monomial d c := by
    by_cases hd1 : d 1 = 0
    · simp [hd1]
    · rw [X, monomial_mul_monomial, C_mul_monomial]
      congr 1
      · congr 1; apply Finsupp.ext; intro k
        fin_cases k <;> simp [Finsupp.single_apply] <;> omega
      · ring
  rw [h0, h1, map_sub]; ring

lemma diffOp_iter_eval_one (l : ℕ) (P : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.eval (fun _ => (1 : ℤ)) (diffOp^[l] P) =
      ∑ d ∈ P.support, P.coeff d * ((d 0 : ℤ) - (d 1 : ℤ)) ^ l := by
  have hiter : ∀ (k : ℕ) (d : Fin 2 →₀ ℕ) (c : ℤ),
      diffOp^[k] (monomial d c) = C (((d 0 : ℤ) - (d 1 : ℤ)) ^ k) * monomial d c := by
    intro k d c
    induction k with
    | zero => simp
    | succ k ih =>
      have hC_pull : ∀ (a : ℤ) (Q : MvPolynomial (Fin 2) ℤ), diffOp (C a * Q) = C a * diffOp Q := by
        intro a Q; unfold diffOp; simp only [pderiv_C_mul]; ring
      rw [Function.iterate_succ_apply', ih, hC_pull, diffOp_monomial, pow_succ]
      rw [← mul_assoc, ← map_mul]
  have hlin : ∀ (k : ℕ) (s : Finset (Fin 2 →₀ ℕ)) (f : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) ℤ),
      diffOp^[k] (∑ d ∈ s, f d) = ∑ d ∈ s, diffOp^[k] (f d) := by
    intro k s f
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp_rw [Function.iterate_succ_apply']
      unfold diffOp
      simp_rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  conv_lhs => rw [P.as_sum]
  rw [hlin, map_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [hiter]
  simp [eval_monomial, mul_comm]

lemma HasCornerOrder.diffOp_pred {m : ℕ} {P : MvPolynomial (Fin 2) ℤ}
    (hP : HasCornerOrder m P) : HasCornerOrder (m - 1) (diffOp P) := by
  have hdiff_add : ∀ A B, diffOp (A + B) = diffOp A + diffOp B := fun A B => by
    unfold diffOp; simp only [map_add]; ring
  have hdiff_neg : ∀ A, diffOp (-A) = -diffOp A := fun A => by
    unfold diffOp; simp only [map_neg]; ring
  induction hP with
  | mono hij G =>
    rename_i i j
    have hpd0 : pderiv 0 ((1 - X 0) ^ i * (1 - X 1) ^ j * G) =
        -(C (i : ℤ) * (1 - X 0) ^ (i - 1) * (1 - X 1) ^ j * G) +
        (1 - X 0) ^ i * (1 - X 1) ^ j * pderiv 0 G := by
      rw [Derivation.leibniz, Derivation.leibniz]
      simp only [pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        map_sub, pderiv_one, zero_sub, mul_neg, mul_one, mul_zero, smul_eq_mul]
      rw [show C (i : ℤ) = (i : MvPolynomial (Fin 2) ℤ) by simp]
      push_cast; ring
    have hpd1 : pderiv 1 ((1 - X 0) ^ i * (1 - X 1) ^ j * G) =
        -(C (j : ℤ) * (1 - X 0) ^ i * (1 - X 1) ^ (j - 1) * G) +
        (1 - X 0) ^ i * (1 - X 1) ^ j * pderiv 1 G := by
      rw [Derivation.leibniz, Derivation.leibniz]
      simp only [pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        map_sub, pderiv_one, zero_sub, mul_neg, mul_one, mul_zero, smul_eq_mul]
      rw [show C (j : ℤ) = (j : MvPolynomial (Fin 2) ℤ) by simp]
      push_cast; ring
    unfold diffOp
    rw [hpd0, hpd1]
    have heq :
        X 0 * (-(C (i : ℤ) * (1 - X 0) ^ (i - 1) * (1 - X 1) ^ j * G) +
                (1 - X 0) ^ i * (1 - X 1) ^ j * pderiv 0 G) -
        X 1 * (-(C (j : ℤ) * (1 - X 0) ^ i * (1 - X 1) ^ (j - 1) * G) +
                (1 - X 0) ^ i * (1 - X 1) ^ j * pderiv 1 G) =
        -((1 - X 0) ^ (i - 1) * (1 - X 1) ^ j * (C (i : ℤ) * X 0 * G)) +
        ((1 - X 0) ^ i * (1 - X 1) ^ (j - 1) * (C (j : ℤ) * X 1 * G)) +
        ((1 - X 0) ^ i * (1 - X 1) ^ j * (X 0 * pderiv 0 G - X 1 * pderiv 1 G)) := by ring
    rw [heq]
    exact HasCornerOrder.add
      (HasCornerOrder.add
        (HasCornerOrder.neg (HasCornerOrder.mono (by omega) _))
        (HasCornerOrder.mono (by omega) _))
      (HasCornerOrder.mono (by omega) _)
  | add _ _ ih1 ih2 => rw [hdiff_add]; exact HasCornerOrder.add ih1 ih2
  | zero =>
    have : diffOp 0 = 0 := by unfold diffOp; simp
    rw [this]; exact HasCornerOrder.zero _
  | neg _ ih => rw [hdiff_neg]; exact HasCornerOrder.neg ih

lemma HasCornerOrder.diffOp_iter_eval_one_eq_zero {m l : ℕ} (hl : l < m)
    {P : MvPolynomial (Fin 2) ℤ} (hP : HasCornerOrder m P) :
    MvPolynomial.eval (fun _ => (1 : ℤ)) (diffOp^[l] P) = 0 := by
  have hiter : ∀ k {n : ℕ} {Q : MvPolynomial (Fin 2) ℤ},
      HasCornerOrder n Q → HasCornerOrder (n - k) (diffOp^[k] Q) := by
    intro k
    induction k with
    | zero => intro n Q hQ; simpa using hQ
    | succ k ih =>
      intro n Q hQ
      rw [Function.iterate_succ_apply']
      simpa [Nat.sub_sub] using (ih hQ).diffOp_pred
  exact (hiter l hP).eval_one_eq_zero (by omega)

/-- Residue extraction operator `π_{r₀, s₀}(P) = ∑_{d 0 ≡ r₀, d 1 ≡ s₀ mod p} c_d X^{d/p}`. -/
noncomputable def extractRes (p r₀ s₀ : ℕ) (P : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial (Fin 2) ℤ :=
  ∑ d ∈ P.support,
    if d 0 % p = r₀ ∧ d 1 % p = s₀ then
      monomial (Finsupp.single 0 (d 0 / p) + Finsupp.single 1 (d 1 / p)) (P.coeff d)
    else 0

lemma extractRes_add (p r₀ s₀ : ℕ) (P Q : MvPolynomial (Fin 2) ℤ) :
    extractRes p r₀ s₀ (P + Q) = extractRes p r₀ s₀ P + extractRes p r₀ s₀ Q := by
  unfold extractRes
  let f : MvPolynomial (Fin 2) ℤ → (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) ℤ := fun R d =>
    if d 0 % p = r₀ ∧ d 1 % p = s₀ then
      monomial (Finsupp.single 0 (d 0 / p) + Finsupp.single 1 (d 1 / p)) (R.coeff d)
    else 0
  have hP : ∑ d ∈ P.support, f P d = ∑ d ∈ P.support ∪ Q.support, f P d :=
    Finset.sum_subset Finset.subset_union_left fun d _ hd => by
      simp [f, MvPolynomial.notMem_support_iff.mp hd]
  have hQ : ∑ d ∈ Q.support, f Q d = ∑ d ∈ P.support ∪ Q.support, f Q d :=
    Finset.sum_subset Finset.subset_union_right fun d _ hd => by
      simp [f, MvPolynomial.notMem_support_iff.mp hd]
  have hPQ : ∑ d ∈ (P + Q).support, f (P + Q) d = ∑ d ∈ P.support ∪ Q.support, f (P + Q) d :=
    Finset.sum_subset (MvPolynomial.support_add) fun d _ hd => by
      have h0 : (P + Q).coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
      simp only [f, h0, map_zero, ite_self]
  change ∑ d ∈ (P + Q).support, f (P + Q) d =
      (∑ d ∈ P.support, f P d) + ∑ d ∈ Q.support, f Q d
  rw [hPQ, hP, hQ, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : d 0 % p = r₀ ∧ d 1 % p = s₀
  · simp only [f, if_pos h, AddMonoidAlgebra.coeff_add]
    exact map_add _ _ _
  · simp only [f, if_neg h, add_zero]

lemma extractRes_C_mul (p r₀ s₀ : ℕ) (c : ℤ) (P : MvPolynomial (Fin 2) ℤ) :
    extractRes p r₀ s₀ (C c * P) = C c * extractRes p r₀ s₀ P := by
  unfold extractRes
  rw [Finset.mul_sum]
  have hsub : (C c * P).support ⊆ P.support := fun d hd => by
    rw [MvPolynomial.mem_support_iff] at hd ⊢
    intro h0; apply hd; rw [MvPolynomial.coeff_C_mul, h0, mul_zero]
  rw [Finset.sum_subset hsub fun d _ hd => by
    have h0 : (C c * P).coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
    by_cases h : d 0 % p = r₀ ∧ d 1 % p = s₀
    · simp only [if_pos h]; exact by rw [h0, map_zero]
    · simp only [if_neg h]]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : d 0 % p = r₀ ∧ d 1 % p = s₀
  · simp only [if_pos h]
    rw [MvPolynomial.coeff_C_mul, C_mul_monomial]
  · simp only [if_neg h, mul_zero]

lemma extractRes_X_pow_mul (p r₀ s₀ : ℕ) (hp : 0 < p) (k : Fin 2) (P : MvPolynomial (Fin 2) ℤ) :
    extractRes p r₀ s₀ (X k ^ p * P) = X k * extractRes p r₀ s₀ P := by
  have heq_sum : ∀ Q : MvPolynomial (Fin 2) ℤ,
      extractRes p r₀ s₀ Q =
        ∑ d ∈ Q.support, extractRes p r₀ s₀ (monomial d (Q.coeff d)) := by
    intro Q
    unfold extractRes
    refine sum_congr rfl fun d _ => ?_
    by_cases h : Q.coeff d = 0
    · simp [h]
    · simp [MvPolynomial.support_monomial, h]
  have hmon : ∀ (d : Fin 2 →₀ ℕ) (c : ℤ),
      extractRes p r₀ s₀ (X k ^ p * monomial d c) = X k * extractRes p r₀ s₀ (monomial d c) := by
    intro d c
    by_cases hc : c = 0
    · simp [hc, extractRes]
    · rw [X_pow_eq_monomial, monomial_mul, one_mul]
      unfold extractRes
      rw [MvPolynomial.support_monomial, if_neg hc, MvPolynomial.support_monomial, if_neg hc]
      simp only [Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_true]
      have hm0 : (Finsupp.single k p + d) 0 % p = d 0 % p := by
        fin_cases k <;> simp [Finsupp.add_apply, Finsupp.single_apply, Nat.add_mod]
      have hm1 : (Finsupp.single k p + d) 1 % p = d 1 % p := by
        fin_cases k <;> simp [Finsupp.add_apply, Finsupp.single_apply, Nat.add_mod]
      rw [hm0, hm1]
      by_cases h : d 0 % p = r₀ ∧ d 1 % p = s₀
      · rw [if_pos h, if_pos h, X, monomial_mul_monomial, one_mul]
        congr 1; congr 1
        apply Finsupp.ext; intro t
        fin_cases k <;> fin_cases t <;>
          simp [Finsupp.single_apply, Nat.add_div_left _ hp] <;> omega
      · simp [h]
  have hlin : ∀ (s : Finset (Fin 2 →₀ ℕ)) (f : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) ℤ),
      extractRes p r₀ s₀ (∑ d ∈ s, f d) = ∑ d ∈ s, extractRes p r₀ s₀ (f d) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [extractRes]
    | insert a s ha ih => rw [Finset.sum_insert ha, extractRes_add, ih, Finset.sum_insert ha]
  conv_lhs => rw [P.as_sum, Finset.mul_sum]
  rw [hlin]
  conv_rhs => rw [heq_sum P, Finset.mul_sum]
  exact sum_congr rfl fun d _ => hmon d (P.coeff d)

lemma extractRes_one_sub_X_pow_mul (p r₀ s₀ : ℕ) (hp : 0 < p) (k : Fin 2)
    (P : MvPolynomial (Fin 2) ℤ) :
    extractRes p r₀ s₀ ((1 - X k ^ p) * P) = (1 - X k) * extractRes p r₀ s₀ P := by
  have hsub : ∀ A B, extractRes p r₀ s₀ (A - B) = extractRes p r₀ s₀ A - extractRes p r₀ s₀ B := by
    intro A B
    have hneg : extractRes p r₀ s₀ (-B) = -extractRes p r₀ s₀ B := by
      simpa using extractRes_C_mul p r₀ s₀ (-1) B
    rw [sub_eq_add_neg, extractRes_add, hneg, ← sub_eq_add_neg]
  rw [sub_mul, one_mul, hsub, extractRes_X_pow_mul p r₀ s₀ hp k P]; ring

lemma extractRes_moment (p r₀ s₀ l : ℕ) (P : MvPolynomial (Fin 2) ℤ) :
    ∑ d ∈ P.support.filter (fun d => d 0 % p = r₀ ∧ d 1 % p = s₀),
      P.coeff d * ((d 0 / p : ℤ) - (d 1 / p : ℤ)) ^ l =
    MvPolynomial.eval (fun _ => (1 : ℤ)) (diffOp^[l] (extractRes p r₀ s₀ P)) := by
  rw [diffOp_iter_eval_one]
  unfold extractRes
  have hlin : ∀ (s : Finset (Fin 2 →₀ ℕ)) (f : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) ℤ),
      MvPolynomial.eval (fun _ => (1 : ℤ)) (diffOp^[l] (∑ d ∈ s, f d)) =
        ∑ d ∈ s, MvPolynomial.eval (fun _ => (1 : ℤ)) (diffOp^[l] (f d)) := by
    intro s f
    have hiter : ∀ k, diffOp^[k] (∑ d ∈ s, f d) = ∑ d ∈ s, diffOp^[k] (f d) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        simp_rw [Function.iterate_succ_apply']
        unfold diffOp; simp_rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hiter, map_sum]
  rw [← diffOp_iter_eval_one, hlin, Finset.sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : d 0 % p = r₀ ∧ d 1 % p = s₀
  · rw [if_pos h, if_pos h, diffOp_iter_eval_one]
    by_cases hc : P.coeff d = 0
    · simp [hc]
    · rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton]
      simp [Finsupp.add_apply, Finsupp.single_apply]
  · simp only [if_neg h]
    have : diffOp^[l] 0 = 0 := by
      clear hlin
      induction l with
      | zero => rfl
      | succ l ih => rw [Function.iterate_succ_apply', ih]; unfold diffOp; simp
    simp [this]

/-- Key moment divisibility (equation (4) of `sondow_vanishing.md`):
for `P = (1 - X₀)^a (1 - X₁)^b R`, every residue pair `(r₀, s₀)` and every `l ≥ 0` satisfies
`p^(⌊a/p⌋ + ⌊b/p⌋ - l) ∣ ∑_{d ≡ (r₀, s₀) mod p} c_d (u - v)^l`. -/
theorem corner_moment_dvd {p a b l : ℕ} (hp : p.Prime)
    (R : MvPolynomial (Fin 2) ℤ) (r₀ s₀ : ℕ) :
    (p : ℤ) ^ (a / p + b / p - l) ∣
      ∑ d ∈ ((1 - X 0) ^ a * (1 - X 1) ^ b * R).support.filter
          (fun d => d 0 % p = r₀ ∧ d 1 % p = s₀),
        ((1 - X 0) ^ a * (1 - X 1) ^ b * R).coeff d *
          ((d 0 / p : ℤ) - (d 1 / p : ℤ)) ^ l := by
  set A₀ := a / p
  set B₀ := b / p
  set m := A₀ + B₀
  rcases prime_dvd_one_sub_X_pow 0 hp with ⟨E0, hE0⟩
  rcases prime_dvd_one_sub_X_pow 1 hp with ⟨E1, hE1⟩
  have hfact : (1 - X 0) ^ a * (1 - X 1) ^ b * R =
      ((1 - X 0 ^ p) + C (p : ℤ) * E0) ^ A₀ *
      ((1 - X 1 ^ p) + C (p : ℤ) * E1) ^ B₀ *
      ((1 - X 0) ^ (a % p) * (1 - X 1) ^ (b % p) * R) := by
    rw [← hE0, ← hE1, ← pow_mul, ← pow_mul]
    have ha : p * A₀ + a % p = a := Nat.div_add_mod a p
    have hb : p * B₀ + b % p = b := Nat.div_add_mod b p
    calc (1 - X 0) ^ a * (1 - X 1) ^ b * R
        = (1 - X 0) ^ (p * A₀ + a % p) * (1 - X 1) ^ (p * B₀ + b % p) * R := by rw [ha, hb]
      _ = _ := by rw [pow_add, pow_add]; ring
  set S := (1 - X 0) ^ (a % p) * (1 - X 1) ^ (b % p) * R
  rw [extractRes_moment, hfact, add_pow, add_pow, Finset.sum_mul, Finset.sum_mul]
  have hlin : ∀ (s : Finset ℕ) (f : ℕ → MvPolynomial (Fin 2) ℤ),
      extractRes p r₀ s₀ (∑ i ∈ s, f i) = ∑ i ∈ s, extractRes p r₀ s₀ (f i) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [extractRes]
    | insert x s hx ih => rw [Finset.sum_insert hx, extractRes_add, ih, Finset.sum_insert hx]
  have hiter_sum : ∀ (s : Finset ℕ) (f : ℕ → MvPolynomial (Fin 2) ℤ),
      MvPolynomial.eval (fun _ => (1 : ℤ)) (diffOp^[l] (∑ i ∈ s, f i)) =
        ∑ i ∈ s, MvPolynomial.eval (fun _ => (1 : ℤ)) (diffOp^[l] (f i)) := by
    intro s f
    have hiter : ∀ k, diffOp^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, diffOp^[k] (f i) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        simp_rw [Function.iterate_succ_apply']
        unfold diffOp; simp_rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hiter, map_sum]
  have hextract_pow : ∀ (k : Fin 2) (n : ℕ) (Q : MvPolynomial (Fin 2) ℤ),
      extractRes p r₀ s₀ ((1 - X k ^ p) ^ n * Q) = (1 - X k) ^ n * extractRes p r₀ s₀ Q := by
    intro k n Q
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, extractRes_one_sub_X_pow_mul p r₀ s₀ hp.pos k, ih,
          ← mul_assoc, ← pow_succ']
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [hlin, hiter_sum]
  refine Finset.dvd_sum fun i hi => Finset.dvd_sum fun j hj => ?_
  have hiA : i ≤ A₀ := by have := mem_range.mp hi; omega
  have hjB : j ≤ B₀ := by have := mem_range.mp hj; omega
  have hterm : ∀ (i j : ℕ), i ≤ A₀ → j ≤ B₀ →
      (1 - X 0 ^ p) ^ i * (C (p : ℤ) * E0) ^ (A₀ - i) * ((A₀.choose i : ℕ) : MvPolynomial (Fin 2) ℤ) *
      ((1 - X 1 ^ p) ^ j * (C (p : ℤ) * E1) ^ (B₀ - j) * ((B₀.choose j : ℕ) : MvPolynomial (Fin 2) ℤ)) * S =
      C ((p : ℤ) ^ (m - (i + j))) *
        ((1 - X 0 ^ p) ^ i * (1 - X 1 ^ p) ^ j *
          (E0 ^ (A₀ - i) * E1 ^ (B₀ - j) * ((A₀.choose i : ℕ) : MvPolynomial (Fin 2) ℤ) *
            ((B₀.choose j : ℕ) : MvPolynomial (Fin 2) ℤ) * S)) := fun i j hiA hjB => by
    rw [mul_pow, mul_pow, ← map_pow, ← map_pow]
    have hpow : (p : ℤ) ^ (A₀ - i) * (p : ℤ) ^ (B₀ - j) = (p : ℤ) ^ (m - (i + j)) := by
      rw [← pow_add]; congr 1; omega
    rw [← hpow, map_mul]; ring
  rw [hterm i j hiA hjB, extractRes_C_mul]
  have hpull : ∀ (k : ℕ) (c : ℤ) (Q : MvPolynomial (Fin 2) ℤ),
      diffOp^[k] (C c * Q) = C c * diffOp^[k] Q := by
    intro k c Q
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      change diffOp (C c * diffOp^[k] Q) = C c * diffOp (diffOp^[k] Q)
      unfold diffOp
      simp only [pderiv_C_mul]
      ring
  rw [hpull, map_mul, eval_C]
  rw [mul_assoc ((1 - X 0 ^ p) ^ i), hextract_pow 0 i, hextract_pow 1 j]
  by_cases hlt : l < i + j
  · have hzero := (HasCornerOrder.mono (le_refl (i + j))
      (extractRes p r₀ s₀ (E0 ^ (A₀ - i) * E1 ^ (B₀ - j) *
        ((A₀.choose i : ℕ) : MvPolynomial (Fin 2) ℤ) *
        ((B₀.choose j : ℕ) : MvPolynomial (Fin 2) ℤ) * S))).diffOp_iter_eval_one_eq_zero hlt
    rw [← mul_assoc ((1 - X 0) ^ i), hzero, mul_zero]; exact dvd_zero _
  · push_neg at hlt
    have hexp : m - l ≤ m - (i + j) := by omega
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hexp) _

/-- Theorem 3.1 (`sondow_vanishing.md`): for `P = (1 - X₀)^a (1 - X₁)^b R ∈ ℤ[X₀, X₁]`
with `a + b ≥ 1`, partial degrees `≤ D`, and prime `p` with `p^2 > D`,
`Q - p * B_p ∈ p^(⌊a/p⌋ + ⌊b/p⌋) ℤ_(p)`. -/
theorem corner_zero_divisibility {p D a b : ℕ} (hp : p.Prime) (hpD : D < p ^ 2)
    (R : MvPolynomial (Fin 2) ℤ) (hab : 1 ≤ a + b)
    (hsupp : ∀ d ∈ ((1 - X 0) ^ a * (1 - X 1) ^ b * R).support, d 0 ≤ D ∧ d 1 ≤ D) :
    let P := (1 - X 0) ^ a * (1 - X 1) ^ b * R
    let hzero : MvPolynomial.eval (fun _ => (1 : ℤ)) P = 0 :=
      (HasCornerOrder.mono (by omega : 1 ≤ a + b) R).eval_one_eq_zero le_rfl
    let M := polyToMatrix P D hsupp hzero
    MemLocPow p (a / p + b / p) ((mass M : ℚ) - (p : ℚ) * logCoeff M 1 p) := by
  intro P hzero M
  set m := a / p + b / p
  -- Express `Q - p * B_p` directly in terms of `P.support`:
  -- `∑_{d 0 ≠ d 1} coeff d P * (-((d 0 % p - d 1 % p) / (d 0 - d 1)))`.
  have hBp : logCoeff M 1 p =
      -∑ d ∈ P.support.filter (fun d => d 0 ≠ d 1),
        (P.coeff d : ℚ) * (((d 0 / p : ℕ) : ℚ) - ((d 1 / p : ℕ) : ℚ)) /
          ((d 0 : ℚ) - (d 1 : ℚ)) := by
    unfold logCoeff
    have hval : ∀ i : Fin (D + 1),
        (∑ t ∈ (Ico 1 (idx i)).filter (fun t => t % 1 = idx i % 1), t.factorization p) =
          i.val / p := by
      intro i
      have hf : (Ico 1 (idx i)).filter (fun t => t % 1 = idx i % 1) = Ico 1 (idx i) := by
        ext t; simp [Nat.mod_one]
      rw [hf]
      have hterm : ∀ t ∈ Ico 1 (idx i), t.factorization p = if p ∣ t then 1 else 0 := by
        intro t ht
        have ht1 : 1 ≤ t := (mem_Ico.mp ht).1
        have htD : t ≤ D := by have := (mem_Ico.mp ht).2; unfold idx at this; omega
        by_cases hpt : p ∣ t
        · rw [if_pos hpt]
          have h1 : 1 ≤ t.factorization p :=
            (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mp (by simpa using hpt)
          have h2 : ¬ p ^ 2 ∣ t := fun h => by
            have := Nat.le_of_dvd (by omega) h; omega
          have h3 : t.factorization p < 2 := by
            by_contra hg; push_neg at hg
            exact h2 ((Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mpr hg)
          omega
        · rw [if_neg hpt]
          exact Nat.factorization_eq_zero_of_not_dvd hpt
      rw [sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id]
      have hcard : ((Ico 1 (i.val + 1)).filter (fun t => p ∣ t)).card = i.val / p := by
        rw [show i.val / p = (Ico 1 (i.val / p + 1)).card by rw [Nat.card_Ico]; exact (Nat.add_sub_cancel _ 1).symm]
        refine Finset.card_bij (fun t _ => t / p) ?_ ?_ ?_
        · intro t ht
          rcases mem_filter.mp ht with ⟨htI, ⟨u, rfl⟩⟩
          rw [mem_Ico] at htI
          have hu : 1 ≤ u := by nlinarith
          have hu' : u ≤ i.val / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; omega)
          exact mem_Ico.mpr ⟨by rw [Nat.mul_div_cancel_left _ hp.pos]; exact hu,
            by rw [Nat.mul_div_cancel_left _ hp.pos]; omega⟩
        · intro t₁ ht₁ t₂ ht₂ heq
          rcases (mem_filter.mp ht₁).2 with ⟨u₁, rfl⟩
          rcases (mem_filter.mp ht₂).2 with ⟨u₂, rfl⟩
          rw [Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hp.pos] at heq
          rw [heq]
        · intro u hu
          rw [mem_Ico] at hu
          refine ⟨p * u, mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, dvd_mul_right p u⟩,
            Nat.mul_div_cancel_left u hp.pos⟩
          · exact Nat.mul_pos hp.pos hu.1
          · have hle : u ≤ i.val / p := by omega
            have hpu : p * u ≤ p * (i.val / p) := Nat.mul_le_mul_left p hle
            have hdiv : p * (i.val / p) ≤ i.val := Nat.mul_div_le i.val p
            omega
      exact hcard
    have hsum_val :
        ∑ i : Fin (D + 1), poleCoeff M i *
          ((∑ t ∈ (Ico 1 (idx i)).filter (fun t => t % 1 = idx i % 1), t.factorization p : ℕ) : ℚ) =
        ∑ i : Fin (D + 1), poleCoeff M i * ((i.val / p : ℕ) : ℚ) := by
      refine sum_congr rfl fun i _ => ?_
      rw [hval i]
    simp_rw [← Nat.cast_sum]
    rw [hsum_val]
    -- Convert `∑ i, poleCoeff M i * (i.val / p)` to `-∑_{d 0 ≠ d 1} coeff d P * ((d 0 / p - d 1 / p)/(d 0 - d 1))`
    have hsum1 :
        ∑ i : Fin (D + 1), poleCoeff M i * ((i.val / p : ℕ) : ℚ) =
        ∑ i : Fin (D + 1), ∑ j ∈ univ.erase i,
          ((M.c i j + M.c j i : ℤ) : ℚ) * ((i.val / p : ℕ) : ℚ) / ((j.val : ℚ) - (i.val : ℚ)) := by
      refine sum_congr rfl fun i _ => ?_
      unfold poleCoeff
      rw [Finset.sum_mul]
      refine sum_congr rfl fun j _ => by unfold idx; push_cast; ring
    rw [hsum1]
    have hswap :
        ∑ i : Fin (D + 1), ∑ j ∈ univ.erase i,
          ((M.c i j + M.c j i : ℤ) : ℚ) * ((i.val / p : ℕ) : ℚ) / ((j.val : ℚ) - (i.val : ℚ)) =
        -∑ i : Fin (D + 1), ∑ j ∈ univ.erase i,
          (M.c i j : ℚ) * (((i.val / p : ℕ) : ℚ) - ((j.val / p : ℕ) : ℚ)) / ((i.val : ℚ) - (j.val : ℚ)) := by
      have hsplit : ∀ i : Fin (D + 1), ∀ j ∈ univ.erase i,
          ((M.c i j + M.c j i : ℤ) : ℚ) * ((i.val / p : ℕ) : ℚ) / ((j.val : ℚ) - (i.val : ℚ)) =
          (M.c i j : ℚ) * ((i.val / p : ℕ) : ℚ) / ((j.val : ℚ) - (i.val : ℚ)) +
          (M.c j i : ℚ) * ((i.val / p : ℕ) : ℚ) / ((j.val : ℚ) - (i.val : ℚ)) := fun i j _ => by
        push_cast; ring
      calc ∑ i : Fin (D + 1), ∑ j ∈ univ.erase i, _
          = (∑ i : Fin (D + 1), ∑ j ∈ univ.erase i,
              (M.c i j : ℚ) * ((i.val / p : ℕ) : ℚ) / ((j.val : ℚ) - (i.val : ℚ))) +
            (∑ i : Fin (D + 1), ∑ j ∈ univ.erase i,
              (M.c j i : ℚ) * ((i.val / p : ℕ) : ℚ) / ((j.val : ℚ) - (i.val : ℚ))) := by
              rw [← Finset.sum_add_distrib]
              refine sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib]; exact sum_congr rfl (hsplit i)
        _ = (∑ i : Fin (D + 1), ∑ j ∈ univ.erase i,
              (M.c i j : ℚ) * ((i.val / p : ℕ) : ℚ) / ((j.val : ℚ) - (i.val : ℚ))) +
            (∑ i : Fin (D + 1), ∑ j ∈ univ.erase i,
              (M.c i j : ℚ) * ((j.val / p : ℕ) : ℚ) / ((i.val : ℚ) - (j.val : ℚ))) := by
              congr 1
              trans ∑ i : Fin (D + 1), ∑ j : Fin (D + 1),
                if i = j then 0 else (M.c j i : ℚ) * ((i.val / p : ℕ) : ℚ) / ((j.val : ℚ) - (i.val : ℚ))
              · refine sum_congr rfl fun i _ => ?_
                rw [← sum_erase_add _ _ (mem_univ i)]; simp only [ite_true, add_zero]
                exact sum_congr rfl fun j hj => by rw [if_neg (ne_of_mem_erase hj).symm]
              trans ∑ j : Fin (D + 1), ∑ i : Fin (D + 1),
                if i = j then 0 else (M.c j i : ℚ) * ((i.val / p : ℕ) : ℚ) / ((j.val : ℚ) - (i.val : ℚ))
              · exact Finset.sum_comm
              · refine sum_congr rfl fun j _ => ?_
                rw [← sum_erase_add _ _ (mem_univ j)]; simp only [ite_true, add_zero]
                exact sum_congr rfl fun i hi => by rw [if_neg (ne_of_mem_erase hi)]
        _ = _ := by
              rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
              refine sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
              refine sum_congr rfl fun j hj => ?_
              have hne : (i.val : ℚ) - (j.val : ℚ) ≠ 0 :=
                sub_ne_zero.mpr (by exact_mod_cast fun h => (ne_of_mem_erase hj).symm (Fin.ext h))
              have hne' : (j.val : ℚ) - (i.val : ℚ) ≠ 0 :=
                sub_ne_zero.mpr (by exact_mod_cast fun h => (ne_of_mem_erase hj) (Fin.ext h))
              field_simp [hne, hne']; ring
    rw [hswap]
    congr 1
    -- Match with `P.support.filter (fun d => d 0 ≠ d 1)`
    rw [show ∑ d ∈ P.support.filter (fun d => d 0 ≠ d 1),
        (P.coeff d : ℚ) * (((d 0 / p : ℕ) : ℚ) - ((d 1 / p : ℕ) : ℚ)) /
          ((d 0 : ℚ) - (d 1 : ℚ)) =
        ∑ i : Fin (D + 1), ∑ j ∈ univ.erase i,
          (M.c i j : ℚ) * (((i.val / p : ℕ) : ℚ) - ((j.val / p : ℕ) : ℚ)) / ((i.val : ℚ) - (j.val : ℚ)) by
      trans ∑ ij ∈ (univ : Finset (Fin (D + 1) × Fin (D + 1))).filter (fun ij => ij.1 ≠ ij.2),
          (M.c ij.1 ij.2 : ℚ) * (((ij.1.val / p : ℕ) : ℚ) - ((ij.2.val / p : ℕ) : ℚ)) /
            ((ij.1.val : ℚ) - (ij.2.val : ℚ))
      · symm
        refine Finset.sum_bij_ne_zero
          (fun ij _ _ => Finsupp.single 0 ij.1.val + Finsupp.single 1 ij.2.val) ?_ ?_ ?_ ?_
        · intro ⟨i, j⟩ hij hne
          refine mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr ?_, ?_⟩
          · intro hc; apply hne
            change (P.coeff (Finsupp.single 0 i.val + Finsupp.single 1 j.val) : ℚ) * _ / _ = 0
            rw [hc]; simp
          · simp only [Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
            exact fun h => (mem_filter.mp hij).2 (Fin.ext h)
        · intro ⟨i₁, j₁⟩ _ _ ⟨i₂, j₂⟩ _ _ heq
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
          simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
          exact Prod.ext (Fin.ext h0) (Fin.ext h1)
        · intro d hd hne
          rcases mem_filter.mp hd with ⟨hdS, hdne⟩
          rcases hsupp d hdS with ⟨h0, h1⟩
          refine ⟨(⟨d 0, by omega⟩, ⟨d 1, by omega⟩),
            mem_filter.mpr ⟨mem_univ _, fun h => hdne (congrArg Fin.val h)⟩, ?_, ?_⟩
          · convert hne using 1
            have hd_eq : Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) = d := by
              ext k; fin_cases k <;> simp [Finsupp.add_apply, Finsupp.single_apply]
            simp [M, polyToMatrix, hd_eq]
          · ext k; fin_cases k <;> simp [Finsupp.add_apply, Finsupp.single_apply]
        · intro ⟨i, j⟩ _ _
          simp only [M, polyToMatrix, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
      · rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_erase_add _ _ (mem_univ i)]
        simp only [ne_eq, not_true_eq_false, ite_false, add_zero]
        exact sum_congr rfl fun j hj => by rw [if_pos (ne_of_mem_erase hj).symm]]
  -- Express `mass M` as `-∑_{d 0 ≠ d 1} coeff d P`
  have hQ : (mass M : ℚ) = -∑ d ∈ P.support.filter (fun d => d 0 ≠ d 1), (P.coeff d : ℚ) := by
    have hsum : ∑ d ∈ P.support, (P.coeff d : ℚ) = 0 := by
      have : MvPolynomial.eval (fun _ => (1 : ℤ)) P = ∑ d ∈ P.support, P.coeff d := by
        rw [MvPolynomial.eval_eq']; exact sum_congr rfl fun d _ => by simp
      exact_mod_cast (this.symm.trans hzero)
    have hsplit := (Finset.sum_filter_add_sum_filter_not P.support (fun d => d 0 ≠ d 1)
      (fun d => (P.coeff d : ℚ))).symm
    rw [hsum] at hsplit
    have hdiag : ∑ d ∈ P.support.filter (fun d => ¬ d 0 ≠ d 1), (P.coeff d : ℚ) =
        (mass M : ℚ) := by
      unfold mass diag
      rw [Int.cast_sum]
      refine Finset.sum_bij_ne_zero
        (fun d _ _ => ⟨d 0, by
          have := (hsupp d (mem_filter.mp (by assumption)).1).1; omega⟩) ?_ ?_ ?_ ?_
      · intro d hd _; exact mem_univ _
      · intro d₁ hd₁ _ d₂ hd₂ _ heq
        have h0 : d₁ 0 = d₂ 0 := congrArg Fin.val heq
        have he1 : d₁ 0 = d₁ 1 := not_not.mp (mem_filter.mp hd₁).2
        have he2 : d₂ 0 = d₂ 1 := not_not.mp (mem_filter.mp hd₂).2
        ext k; fin_cases k <;> dsimp <;> omega
      · intro i _ hne
        let d : Fin 2 →₀ ℕ := Finsupp.single 0 i.val + Finsupp.single 1 i.val
        refine ⟨d, mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr ?_, ?_⟩, ?_, ?_⟩
        · intro hc; exact hne (by simp [M, polyToMatrix, d, hc])
        · simp [d]
        · simpa [M, polyToMatrix, d] using hne
        · ext; simp [d]
      · intro d hd _
        have he : d 0 = d 1 := not_not.mp (mem_filter.mp hd).2
        have hd_eq : Finsupp.single 0 (d 0) + Finsupp.single 1 (d 0) = d := by
          ext k; fin_cases k <;> simp [Finsupp.add_apply, Finsupp.single_apply, he]
        simp [M, polyToMatrix, hd_eq]
    linarith [hsplit, hdiag]
  -- Combine into the exact equation (3) of `sondow_vanishing.md`!
  rw [hQ, hBp, mul_neg, sub_neg_eq_add]
  have hcomb :
      -(∑ d ∈ P.support.filter (fun d => d 0 ≠ d 1), (P.coeff d : ℚ)) +
      (p : ℚ) * ∑ d ∈ P.support.filter (fun d => d 0 ≠ d 1),
        (P.coeff d : ℚ) * (((d 0 / p : ℕ) : ℚ) - ((d 1 / p : ℕ) : ℚ)) /
          ((d 0 : ℚ) - (d 1 : ℚ)) =
      -∑ d ∈ P.support.filter (fun d => d 0 % p ≠ d 1 % p),
        (P.coeff d : ℚ) *
          (((d 0 % p : ℤ) - (d 1 % p : ℤ) : ℚ) / ((d 0 : ℚ) - (d 1 : ℚ))) := by
    have hsub1 :
        -(∑ d ∈ P.support.filter (fun d => d 0 ≠ d 1), (P.coeff d : ℚ)) +
        (p : ℚ) * ∑ d ∈ P.support.filter (fun d => d 0 ≠ d 1),
          (P.coeff d : ℚ) * (((d 0 / p : ℕ) : ℚ) - ((d 1 / p : ℕ) : ℚ)) /
            ((d 0 : ℚ) - (d 1 : ℚ)) =
        -∑ d ∈ P.support.filter (fun d => d 0 ≠ d 1),
          (P.coeff d : ℚ) *
            (((d 0 % p : ℤ) - (d 1 % p : ℤ) : ℚ) / ((d 0 : ℚ) - (d 1 : ℚ))) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine sum_congr rfl fun d hd => ?_
      have hdne : (d 0 : ℚ) - (d 1 : ℚ) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast (mem_filter.mp hd).2)
      have ha0 : (d 0 : ℚ) = (d 0 % p : ℕ) + (p : ℚ) * (d 0 / p : ℕ) := by
        exact_mod_cast (Nat.mod_add_div (d 0) p).symm
      have ha1 : (d 1 : ℚ) = (d 1 % p : ℕ) + (p : ℚ) * (d 1 / p : ℕ) := by
        exact_mod_cast (Nat.mod_add_div (d 1) p).symm
      push_cast
      field_simp [hdne]
      have hsub_id : ((d 0 : ℚ) - (d 1 : ℚ)) - (p : ℚ) * (((d 0 / p : ℕ) : ℚ) - ((d 1 / p : ℕ) : ℚ)) =
          ((d 0 % p : ℕ) : ℚ) - ((d 1 % p : ℕ) : ℚ) := by linarith [ha0, ha1]
      have : -((d 0 : ℚ) - (d 1 : ℚ)) + (p : ℚ) * (((d 0 / p : ℕ) : ℚ) - ((d 1 / p : ℕ) : ℚ)) =
          -(((d 0 % p : ℕ) : ℚ) - ((d 1 % p : ℕ) : ℚ)) := by linarith [hsub_id]
      have hcast0 : (((d 0 : ℤ) % (p : ℤ) : ℤ) : ℚ) = ((d 0 % p : ℕ) : ℚ) := by exact_mod_cast rfl
      have hcast1 : (((d 1 : ℤ) % (p : ℤ) : ℤ) : ℚ) = ((d 1 % p : ℕ) : ℚ) := by exact_mod_cast rfl
      rw [hcast0, hcast1]
      rw [this]; ring
    rw [hsub1]
    congr 1
    symm
    refine Finset.sum_subset ?_ ?_
    · intro d hd
      rcases mem_filter.mp hd with ⟨hdS, hmne⟩
      exact mem_filter.mpr ⟨hdS, fun heq => hmne (by rw [heq])⟩
    · intro d hd hnot
      have hmeq : d 0 % p = d 1 % p := by
        by_contra hmne
        exact hnot (mem_filter.mpr ⟨(mem_filter.mp hd).1, hmne⟩)
      have hcast0 : (((d 0 : ℤ) % (p : ℤ) : ℤ) : ℚ) = ((d 0 % p : ℕ) : ℚ) := by exact_mod_cast rfl
      have hcast1 : (((d 1 : ℤ) % (p : ℤ) : ℤ) : ℚ) = ((d 1 % p : ℕ) : ℚ) := by exact_mod_cast rfl
      rw [hcast0, hcast1, hmeq]; ring
  -- Group by `(r₀, s₀) ∈ (range p ×ˢ range p)` with `r₀ ≠ s₀` and apply geometric expansion!
  have hgeom : ∀ (r₀ s₀ : ℕ), r₀ < p → s₀ < p → r₀ ≠ s₀ →
      MemLocPow p m (∑ d ∈ P.support.filter (fun d => d 0 % p = r₀ ∧ d 1 % p = s₀),
        (P.coeff d : ℚ) *
          (((r₀ : ℤ) - (s₀ : ℤ) : ℚ) /
            (((r₀ : ℤ) - (s₀ : ℤ) : ℚ) + (p : ℚ) * ((d 0 / p : ℤ) - (d 1 / p : ℤ))))) := by
    intro r₀ s₀ hr₀ hs₀ hne
    have hndvd : ¬ (p : ℤ) ∣ (r₀ : ℤ) - (s₀ : ℤ) := by
      intro hd
      have hpos : |(r₀ : ℤ) - (s₀ : ℤ)| < (p : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
      have hnz : (r₀ : ℤ) - (s₀ : ℤ) ≠ 0 := by omega
      have hle : (p : ℤ) ≤ |(r₀ : ℤ) - (s₀ : ℤ)| := Int.le_of_dvd (abs_pos.mpr hnz) (by
        rcases le_or_gt 0 ((r₀ : ℤ) - (s₀ : ℤ)) with h0 | h0
        · rwa [abs_of_nonneg h0]
        · rwa [abs_of_neg h0, dvd_neg])
      omega
    have hdelta_ne : ((r₀ : ℤ) - (s₀ : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : (r₀ : ℤ) - (s₀ : ℤ) ≠ 0)
    by_cases hm0 : m = 0
    · rw [hm0]
      refine MemLocPow.sum hp _ _ fun d _ => ?_
      set δ : ℤ := (r₀ : ℤ) - (s₀ : ℤ)
      set w : ℤ := (d 0 / p : ℤ) - (d 1 / p : ℤ)
      have hden_ndvd : ¬ (p : ℤ) ∣ δ + (p : ℤ) * w := fun hd =>
        hndvd ((Int.dvd_add_left (dvd_mul_right _ _)).mp hd)
      refine ⟨P.coeff d * δ, δ + (p : ℤ) * w, hden_ndvd, ?_⟩
      have hden_ne : (δ : ℚ) + (p : ℚ) * (w : ℚ) ≠ 0 := by
        intro h0
        have : δ + (p : ℤ) * w = 0 := by exact_mod_cast h0
        exact hden_ndvd (this ▸ dvd_zero _)
      simp only [δ, w, pow_zero, one_mul] at hden_ne ⊢
      push_cast at hden_ne ⊢
      field_simp [hden_ne]
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    -- Subtract the finite geometric sum `∑_{l=0}^{m-1} (-p)^l (u - v)^l / (r₀ - s₀)^l`
    set Srs := P.support.filter (fun d => d 0 % p = r₀ ∧ d 1 % p = s₀)
    have hdiff_mem : MemLocPow p m
        ((∑ d ∈ Srs, (P.coeff d : ℚ) *
            (((r₀ : ℤ) - (s₀ : ℤ) : ℚ) /
              (((r₀ : ℤ) - (s₀ : ℤ) : ℚ) + (p : ℚ) * ((d 0 / p : ℤ) - (d 1 / p : ℤ))))) -
         (∑ l ∈ range m,
            ((-p : ℚ) ^ l / ((r₀ : ℤ) - (s₀ : ℤ) : ℚ) ^ l) *
            ∑ d ∈ Srs, (P.coeff d : ℚ) * ((d 0 / p : ℤ) - (d 1 / p : ℤ)) ^ l)) := by
      have hswap_geom :
          ∑ l ∈ range m,
            ((-p : ℚ) ^ l / ((r₀ : ℤ) - (s₀ : ℤ) : ℚ) ^ l) *
            ∑ d ∈ Srs, (P.coeff d : ℚ) * ((d 0 / p : ℤ) - (d 1 / p : ℤ)) ^ l =
          ∑ d ∈ Srs, (P.coeff d : ℚ) *
            ∑ l ∈ range m, ((-p : ℚ) * ((d 0 / p : ℤ) - (d 1 / p : ℤ)) / ((r₀ : ℤ) - (s₀ : ℤ) : ℚ)) ^ l := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun d _ => sum_congr rfl fun l _ => ?_
        rw [div_pow, mul_pow]; ring
      rw [hswap_geom, ← Finset.sum_sub_distrib]
      refine MemLocPow.sum hp _ _ fun d _ => ?_
      set δ : ℤ := (r₀ : ℤ) - (s₀ : ℤ)
      set w : ℤ := (d 0 / p : ℤ) - (d 1 / p : ℤ)
      have hδ_ne : (δ : ℚ) ≠ 0 := by exact_mod_cast (by omega : δ ≠ 0)
      have hden_ndvd : ¬ (p : ℤ) ∣ δ + (p : ℤ) * w := fun hd =>
        hndvd ((Int.dvd_add_left (dvd_mul_right _ _)).mp hd)
      have hden_ne : (δ : ℚ) + (p : ℚ) * (w : ℚ) ≠ 0 := by
        intro h0
        have : δ + (p : ℤ) * w = 0 := by exact_mod_cast h0
        exact hden_ndvd (this ▸ dvd_zero _)
      -- Finite geometric identity: `δ/(δ+pw) - ∑_{l<m} (-pw/δ)^l = (-pw)^m / (δ^(m-1)(δ+pw))`
      have hgid : (δ : ℚ) / ((δ : ℚ) + (p : ℚ) * (w : ℚ)) -
          ∑ l ∈ range m, (-(p : ℚ) * (w : ℚ) / (δ : ℚ)) ^ l =
          ((-(p : ℚ) * (w : ℚ)) ^ m) / ((δ : ℚ) ^ (m - 1) * ((δ : ℚ) + (p : ℚ) * (w : ℚ))) := by
        set r : ℚ := -(p : ℚ) * (w : ℚ) / (δ : ℚ)
        have h1mr : 1 - r = ((δ : ℚ) + (p : ℚ) * (w : ℚ)) / (δ : ℚ) := by
          simp only [r]; field_simp [hδ_ne]; ring
        have h1mr_ne : 1 - r ≠ 0 := by rw [h1mr]; exact div_ne_zero hden_ne hδ_ne
        have hgs : (∑ l ∈ range m, r ^ l) * (1 - r) = 1 - r ^ m := geom_sum_mul_neg r m
        have hval : ∑ l ∈ range m, r ^ l = (1 - r ^ m) / (1 - r) :=
          (eq_div_iff h1mr_ne).mpr hgs
        rw [hval, h1mr]
        have hpowδ : (δ : ℚ) ^ m = (δ : ℚ) * (δ : ℚ) ^ (m - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hm1]
        simp only [r, div_pow]
        field_simp [hδ_ne, hden_ne, pow_ne_zero m hδ_ne, pow_ne_zero (m - 1) hδ_ne]
        rw [hpowδ]
        field_simp [hδ_ne, pow_ne_zero (m - 1) hδ_ne]
        ring
      rw [show (((r₀ : ℤ) - (s₀ : ℤ) : ℚ) / (((r₀ : ℤ) - (s₀ : ℤ) : ℚ) + (p : ℚ) * ((d 0 / p : ℤ) - (d 1 / p : ℤ)))) =
          (δ : ℚ) / ((δ : ℚ) + (p : ℚ) * (w : ℚ)) by
        simp only [δ, w]; push_cast; rfl]
      rw [show (∑ l ∈ range m, ((-p : ℚ) * ((d 0 / p : ℤ) - (d 1 / p : ℤ)) / ((r₀ : ℤ) - (s₀ : ℤ) : ℚ)) ^ l) =
          ∑ l ∈ range m, (-(p : ℚ) * (w : ℚ) / (δ : ℚ)) ^ l by
        refine sum_congr rfl fun l _ => ?_; simp only [δ, w]; push_cast; rfl]
      rw [← mul_sub, hgid]
      have hden_ndvd_prod : ¬ (p : ℤ) ∣ δ ^ (m - 1) * (δ + (p : ℤ) * w) := by
        intro hd
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        rcases hp_int.dvd_or_dvd hd with h1 | h2
        · exact hndvd (hp_int.dvd_of_dvd_pow h1)
        · exact hden_ndvd h2
      refine ⟨P.coeff d * (-(w : ℤ)) ^ m,
        δ ^ (m - 1) * (δ + (p : ℤ) * w), hden_ndvd_prod, ?_⟩
      push_cast
      have hden_prod_ne : (δ : ℚ) ^ (m - 1) * ((δ : ℚ) + (p : ℚ) * (w : ℚ)) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hδ_ne) hden_ne
      field_simp [hden_prod_ne]
      rw [show -(p * w : ℚ) = (p : ℚ) * -(w : ℚ) by ring, mul_pow]
      ring
    have hsum_mem : MemLocPow p m
        (∑ l ∈ range m,
          ((-p : ℚ) ^ l / ((r₀ : ℤ) - (s₀ : ℤ) : ℚ) ^ l) *
          ∑ d ∈ Srs, (P.coeff d : ℚ) * ((d 0 / p : ℤ) - (d 1 / p : ℤ)) ^ l) := by
      refine MemLocPow.sum hp _ _ fun l hl => ?_
      have hlm : l < m := mem_range.mp hl
      have hdiv := corner_moment_dvd (a := a) (b := b) (l := l) hp R r₀ s₀
      have hndvd_pow : ¬ (p : ℤ) ∣ ((r₀ : ℤ) - (s₀ : ℤ)) ^ l := fun hd =>
        hndvd ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd)
      rcases hdiv with ⟨q, hq⟩
      refine ⟨(-1 : ℤ) ^ l * q, ((r₀ : ℤ) - (s₀ : ℤ)) ^ l, hndvd_pow, ?_⟩
      have hpow_ne : ((r₀ : ℚ) - (s₀ : ℚ)) ^ l ≠ 0 := by
        simpa using pow_ne_zero l hdelta_ne
      have hcast :
          ∑ d ∈ Srs, (P.coeff d : ℚ) * ((d 0 / p : ℤ) - (d 1 / p : ℤ)) ^ l =
          (p : ℚ) ^ (m - l) * (q : ℚ) := by
        exact_mod_cast hq
      rw [hcast]
      push_cast
      rw [show (-p : ℚ) ^ l = (-1 : ℚ) ^ l * (p : ℚ) ^ l by rw [← mul_pow]; ring]
      have hpm : (p : ℚ) ^ l * (p : ℚ) ^ (m - l) = (p : ℚ) ^ m := by
        rw [← pow_add, Nat.add_sub_cancel' hlm.le]
      field_simp [hpow_ne]
      rw [hpm]; ring
    have := MemLocPow.add hp hdiff_mem hsum_mem
    simpa using this
  -- Rewrite the full sum as sum over `(r₀, s₀) ∈ range p ×ˢ range p` with `r₀ ≠ s₀`.
  rw [hcomb]
  refine MemLocPow.neg ?_
  have hpart :
      ∑ d ∈ P.support.filter (fun d => d 0 % p ≠ d 1 % p),
        (P.coeff d : ℚ) *
          (((d 0 % p : ℤ) - (d 1 % p : ℤ) : ℚ) / ((d 0 : ℚ) - (d 1 : ℚ))) =
      ∑ r₀ ∈ range p, ∑ s₀ ∈ (range p).erase r₀,
        ∑ d ∈ P.support.filter (fun d => d 0 % p = r₀ ∧ d 1 % p = s₀),
          (P.coeff d : ℚ) *
            (((r₀ : ℤ) - (s₀ : ℤ) : ℚ) /
              (((r₀ : ℤ) - (s₀ : ℤ) : ℚ) + (p : ℚ) * ((d 0 / p : ℤ) - (d 1 / p : ℤ)))) := by
    trans ∑ r₀ ∈ range p, ∑ s₀ ∈ (range p).erase r₀,
        ∑ d ∈ P.support.filter (fun d => d 0 % p = r₀ ∧ d 1 % p = s₀),
          (P.coeff d : ℚ) *
            (((d 0 % p : ℤ) - (d 1 % p : ℤ) : ℚ) / ((d 0 : ℚ) - (d 1 : ℚ)))
    · have hbi : ∀ d ∈ P.support.filter (fun d => d 0 % p ≠ d 1 % p),
          d 0 % p ∈ range p ∧ d 1 % p ∈ (range p).erase (d 0 % p) := fun d hd =>
        ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),
          mem_erase.mpr ⟨(mem_filter.mp hd).2.symm, mem_range.mpr (Nat.mod_lt _ hp.pos)⟩⟩
      simp_rw [Finset.sum_filter]
      symm
      trans ∑ r₀ ∈ range p, ∑ d ∈ P.support,
          if d 0 % p = r₀ ∧ d 0 % p ≠ d 1 % p then
            (P.coeff d : ℚ) *
              (((d 0 % p : ℤ) - (d 1 % p : ℤ) : ℚ) / ((d 0 : ℚ) - (d 1 : ℚ)))
          else 0
      · refine sum_congr rfl fun r₀ _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun d _ => ?_
        by_cases h1 : d 0 % p = r₀ ∧ d 0 % p ≠ d 1 % p
        · rw [if_pos h1, Finset.sum_eq_single (d 1 % p)]
          · simp [h1.1]
          · intro s₀ _ hs₀; simp [Ne.symm hs₀]
          · intro hnot
            exact absurd (mem_erase.mpr ⟨by rw [← h1.1]; exact h1.2.symm,
              mem_range.mpr (Nat.mod_lt _ hp.pos)⟩) hnot
        · rw [if_neg h1]
          refine sum_eq_zero fun s₀ hs₀ => ?_
          rw [if_neg]
          intro ⟨hr, hs⟩
          exact h1 ⟨hr, by rw [hr, hs]; exact (mem_erase.mp hs₀).1.symm⟩
      · rw [Finset.sum_comm]
        refine sum_congr rfl fun d _ => ?_
        by_cases hne : d 0 % p ≠ d 1 % p
        · rw [if_pos hne, Finset.sum_eq_single (d 0 % p)]
          · simp [hne]
          · intro r₀ _ hr₀; simp [Ne.symm hr₀]
          · intro hnot; exact absurd (mem_range.mpr (Nat.mod_lt _ hp.pos)) hnot
        · rw [if_neg hne]
          exact sum_eq_zero fun r₀ _ => if_neg fun h => hne h.2
    · refine sum_congr rfl fun r₀ _ => sum_congr rfl fun s₀ _ => sum_congr rfl fun d hd => ?_
      rcases (mem_filter.mp hd).2 with ⟨hr, hs⟩
      have hd0 : (d 0 : ℚ) = (r₀ : ℚ) + (p : ℚ) * (d 0 / p : ℕ) := by
        rw [← hr]; exact_mod_cast (Nat.mod_add_div (d 0) p).symm
      have hd1 : (d 1 : ℚ) = (s₀ : ℚ) + (p : ℚ) * (d 1 / p : ℕ) := by
        rw [← hs]; exact_mod_cast (Nat.mod_add_div (d 1) p).symm
      have hm0 : (((d 0 : ℤ) % (p : ℤ) : ℤ) : ℚ) = (r₀ : ℚ) := by
        rw [show (d 0 : ℤ) % (p : ℤ) = ((d 0 % p : ℕ) : ℤ) by exact_mod_cast rfl, hr]; norm_cast
      have hm1 : (((d 1 : ℤ) % (p : ℤ) : ℤ) : ℚ) = (s₀ : ℚ) := by
        rw [show (d 1 : ℤ) % (p : ℤ) = ((d 1 % p : ℕ) : ℤ) by exact_mod_cast rfl, hs]; norm_cast
      have hq0 : (((d 0 : ℤ) / (p : ℤ) : ℤ) : ℚ) = ((d 0 / p : ℕ) : ℚ) := by exact_mod_cast rfl
      have hq1 : (((d 1 : ℤ) / (p : ℤ) : ℤ) : ℚ) = ((d 1 / p : ℕ) : ℚ) := by exact_mod_cast rfl
      push_cast
      rw [hm0, hm1, hq0, hq1]
      congr 2; linarith [hd0, hd1]
  rw [hpart]
  refine MemLocPow.sum hp _ _ fun r₀ hr₀ => MemLocPow.sum hp _ _ fun s₀ hs₀ => ?_
  exact hgeom r₀ s₀ (mem_range.mp hr₀) (mem_range.mp (mem_of_mem_erase hs₀)) (mem_erase.mp hs₀).1.symm

end MellinBarriers
