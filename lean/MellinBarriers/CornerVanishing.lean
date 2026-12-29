import Mathlib
import MellinBarriers.Defs
import MellinBarriers.PrimeBounds
import MellinBarriers.Mertens
import MellinBarriers.CornerZeros

/-!
# Total-order corner divisibility and Sondow symmetric vanishing

Completes Theorem~\ref{th:corner} of the paper:
- `total_order_divisibility`: if `HasCornerOrder ν P` with `ν ≥ 1`, partial degree `≤ D`,
  and `p^2 > D` (`p` prime), then `Q - p * B_p ∈ p^(⌊ν/p⌋ - 1) ℤ_(p)`.
- `sondow_symmetric_divisibility`: for `P = ∑_{n=M}^U d_n [X₀(1-X₀)X₁(1-X₁)]^n`
  with `1 ≤ M ≤ U`, exact logarithmic cancellation implies
  `∏_{√(2U) < p ≤ M} p^(2⌊M/p⌋) ∣ Q`.
- `sondow_symmetric_vanishing`: for fixed `C ≥ 1` and `c > 0`, if `M ≤ U ≤ C * M`
  and `|d_n| ≤ exp(c * M)`, exact logarithmic cancellation forces `Q = 0`
  for all sufficiently large `M`.
-/

open Finset BigOperators MvPolynomial

namespace MellinBarriers

/-- Exact corner defect functional:
`cornerDefect p P = - ∑_{d 0 % p ≠ d 1 % p} P.coeff d * ((d 0 % p - d 1 % p) / (d 0 - d 1))`.
Coincides with `mass M - p * logCoeff M 1 p` whenever `P` is supported in `[0, D]²` with `D < p²`. -/
noncomputable def cornerDefect (p : ℕ) (P : MvPolynomial (Fin 2) ℤ) : ℚ :=
  -∑ d ∈ P.support.filter (fun d => d 0 % p ≠ d 1 % p),
    (P.coeff d : ℚ) *
      (((d 0 % p : ℤ) - (d 1 % p : ℤ) : ℚ) / ((d 0 : ℚ) - (d 1 : ℚ)))

lemma cornerDefect_zero (p : ℕ) : cornerDefect p 0 = 0 := by
  simp [cornerDefect]

lemma cornerDefect_neg (p : ℕ) (P : MvPolynomial (Fin 2) ℤ) :
    cornerDefect p (-P) = -cornerDefect p P := by
  unfold cornerDefect
  rw [MvPolynomial.support_neg, neg_neg]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.coeff_neg]
  push_cast; ring

lemma cornerDefect_add (p : ℕ) (P Q : MvPolynomial (Fin 2) ℤ) :
    cornerDefect p (P + Q) = cornerDefect p P + cornerDefect p Q := by
  unfold cornerDefect
  let g : MvPolynomial (Fin 2) ℤ → (Fin 2 →₀ ℕ) → ℚ := fun R d =>
    if d 0 % p ≠ d 1 % p then
      (R.coeff d : ℚ) * (((d 0 % p : ℤ) - (d 1 % p : ℤ) : ℚ) / ((d 0 : ℚ) - (d 1 : ℚ)))
    else 0
  have hP : ∑ d ∈ P.support, g P d = ∑ d ∈ P.support ∪ Q.support, g P d :=
    Finset.sum_subset Finset.subset_union_left fun d _ hd => by
      simp [g, MvPolynomial.notMem_support_iff.mp hd]
  have hQ : ∑ d ∈ Q.support, g Q d = ∑ d ∈ P.support ∪ Q.support, g Q d :=
    Finset.sum_subset Finset.subset_union_right fun d _ hd => by
      simp [g, MvPolynomial.notMem_support_iff.mp hd]
  have hPQ : ∑ d ∈ (P + Q).support, g (P + Q) d = ∑ d ∈ P.support ∪ Q.support, g (P + Q) d :=
    Finset.sum_subset MvPolynomial.support_add fun d _ hd => by
      have h0 : (P + Q).coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
      simp only [g, h0, Int.cast_zero, zero_mul, ite_self]
  simp_rw [Finset.sum_filter]
  change -(∑ d ∈ (P + Q).support, g (P + Q) d) =
      -(∑ d ∈ P.support, g P d) + -(∑ d ∈ Q.support, g Q d)
  rw [hPQ, hP, hQ, ← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  by_cases h : d 0 % p ≠ d 1 % p
  · simp only [g, if_pos h]
    rw [show (P + Q).coeff d = P.coeff d + Q.coeff d from by
      change (AddMonoidAlgebra.coeff (P + Q)) d = _
      rw [AddMonoidAlgebra.coeff_add]; rfl]
    push_cast; ring
  · simp only [g, if_neg h, add_zero]

/-- `cornerDefect p ((1 - X₀)^a (1 - X₁)^b R) ∈ p^(⌊a/p⌋ + ⌊b/p⌋) ℤ_(p)` for all primes `p`
(no degree restriction needed!). -/
lemma cornerDefect_monomial_memLocPow {p a b : ℕ} (hp : p.Prime)
    (R : MvPolynomial (Fin 2) ℤ) :
    MemLocPow p (a / p + b / p) (cornerDefect p ((1 - X 0) ^ a * (1 - X 1) ^ b * R)) := by
  set P : MvPolynomial (Fin 2) ℤ := (1 - X 0) ^ a * (1 - X 1) ^ b * R
  set m : ℕ := a / p + b / p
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
    have hdelta_ne : ((r₀ : ℤ) - (s₀ : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast (by omega : (r₀ : ℤ) - (s₀ : ℤ) ≠ 0)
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
      have hgid : (δ : ℚ) / ((δ : ℚ) + (p : ℚ) * (w : ℚ)) -
          ∑ l ∈ range m, (-(p : ℚ) * (w : ℚ) / (δ : ℚ)) ^ l =
          ((-(p : ℚ) * (w : ℚ)) ^ m) / ((δ : ℚ) ^ (m - 1) * ((δ : ℚ) + (p : ℚ) * (w : ℚ))) := by
        set r : ℚ := -(p : ℚ) * (w : ℚ) / (δ : ℚ)
        have h1mr : 1 - r = ((δ : ℚ) + (p : ℚ) * (w : ℚ)) / (δ : ℚ) := by
          simp only [r]; field_simp [hδ_ne]; ring
        have h1mr_ne : 1 - r ≠ 0 := by rw [h1mr]; exact div_ne_zero hden_ne hδ_ne
        have hval : ∑ l ∈ range m, r ^ l = (1 - r ^ m) / (1 - r) :=
          (eq_div_iff h1mr_ne).mpr (geom_sum_mul_neg r m)
        rw [hval, h1mr]
        have hpowδ : (δ : ℚ) ^ m = (δ : ℚ) * (δ : ℚ) ^ (m - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hm1]
        simp only [r, div_pow]
        field_simp [hδ_ne, hden_ne, pow_ne_zero m hδ_ne, pow_ne_zero (m - 1) hδ_ne]
        rw [hpowδ]
        field_simp [hδ_ne, pow_ne_zero (m - 1) hδ_ne]
        ring
      rw [show (((r₀ : ℤ) - (s₀ : ℤ) : ℚ) / (((r₀ : ℤ) - (s₀ : ℤ) : ℚ) + (p : ℚ) * ((d 0 / p : ℤ) - (d 1 / p : ℤ)))) =
          (δ : ℚ) / ((δ : ℚ) + (p : ℚ) * (w : ℚ)) by simp only [δ, w]; push_cast; rfl]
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
      refine ⟨P.coeff d * (-(w : ℤ)) ^ m, δ ^ (m - 1) * (δ + (p : ℤ) * w), hden_ndvd_prod, ?_⟩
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
      rcases corner_moment_dvd (a := a) (b := b) (l := l) hp R r₀ s₀ with ⟨q, hq⟩
      have hndvd_pow : ¬ (p : ℤ) ∣ ((r₀ : ℤ) - (s₀ : ℤ)) ^ l := fun hd =>
        hndvd ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd)
      refine ⟨(-1 : ℤ) ^ l * q, ((r₀ : ℤ) - (s₀ : ℤ)) ^ l, hndvd_pow, ?_⟩
      have hpow_ne : ((r₀ : ℚ) - (s₀ : ℚ)) ^ l ≠ 0 := by
        simpa using pow_ne_zero l hdelta_ne
      have hcast :
          ∑ d ∈ Srs, (P.coeff d : ℚ) * ((d 0 / p : ℤ) - (d 1 / p : ℤ)) ^ l =
          (p : ℚ) ^ (m - l) * (q : ℚ) := by exact_mod_cast hq
      rw [hcast]
      push_cast
      rw [show (-p : ℚ) ^ l = (-1 : ℚ) ^ l * (p : ℚ) ^ l by rw [← mul_pow]; ring]
      have hpm : (p : ℚ) ^ l * (p : ℚ) ^ (m - l) = (p : ℚ) ^ m := by
        rw [← pow_add, Nat.add_sub_cancel' hlm.le]
      field_simp [hpow_ne]
      rw [hpm]; ring
    simpa using MemLocPow.add hp hdiff_mem hsum_mem
  unfold cornerDefect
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
    · simp_rw [Finset.sum_filter]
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

/-- For any polynomial `P` of total corner order `≥ ν`,
`cornerDefect p P ∈ p^(⌊ν/p⌋ - 1) ℤ_(p)`. -/
lemma cornerDefect_hasCornerOrder_memLocPow {p ν : ℕ} (hp : p.Prime)
    {P : MvPolynomial (Fin 2) ℤ} (hP : HasCornerOrder ν P) :
    MemLocPow p (ν / p - 1) (cornerDefect p P) := by
  induction hP with
  | mono hij G =>
    rename_i i j
    have hexp : ν / p - 1 ≤ i / p + j / p := by
      have hi : i < p * (i / p + 1) := by
        have := Nat.mod_add_div i p; have := Nat.mod_lt i hp.pos; nlinarith
      have hj : j < p * (j / p + 1) := by
        have := Nat.mod_add_div j p; have := Nat.mod_lt j hp.pos; nlinarith
      have hsum : ν < p * (i / p + j / p + 2) := by nlinarith
      have hq : ν / p < i / p + j / p + 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by nlinarith)
      exact Nat.sub_le_of_le_add (Nat.le_of_lt_succ hq)
    exact MemLocPow.mono hexp (cornerDefect_monomial_memLocPow hp G)
  | add _ _ ih1 ih2 => rw [cornerDefect_add]; exact MemLocPow.add hp ih1 ih2
  | zero => rw [cornerDefect_zero]; exact MemLocPow.zero hp _
  | neg _ ih => rw [cornerDefect_neg]; exact MemLocPow.neg ih

/-- For any polynomial `P` supported in `[0, D]²` with `P(1,1) = 0` and prime `p` with `p^2 > D`,
`mass M - p * logCoeff M 1 p = cornerDefect p P`. -/
lemma mass_sub_logCoeff_eq_cornerDefect {p D : ℕ} (hp : p.Prime) (hpD : D < p ^ 2)
    (P : MvPolynomial (Fin 2) ℤ)
    (hsupp : ∀ d ∈ P.support, d 0 ≤ D ∧ d 1 ≤ D)
    (hzero : MvPolynomial.eval (fun _ => (1 : ℤ)) P = 0) :
    let M := polyToMatrix P D hsupp hzero
    (mass M : ℚ) - (p : ℚ) * logCoeff M 1 p = cornerDefect p P := by
  intro M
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
          have h2 : ¬ p ^ 2 ∣ t := fun h => by have := Nat.le_of_dvd (by omega) h; omega
          have h3 : t.factorization p < 2 := by
            by_contra hg; push Not at hg
            exact h2 ((Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mpr hg)
          omega
        · rw [if_neg hpt]; exact Nat.factorization_eq_zero_of_not_dvd hpt
      rw [sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id]
      have hcard : ((Ico 1 (i.val + 1)).filter (fun t => p ∣ t)).card = i.val / p := by
        rw [show i.val / p = (Ico 1 (i.val / p + 1)).card by
          rw [Nat.card_Ico]; exact (Nat.add_sub_cancel _ 1).symm]
        refine Finset.card_bij (fun t _ => t / p) ?_ ?_ ?_
        · intro t ht
          rcases mem_filter.mp ht with ⟨htI, ⟨u, rfl⟩⟩
          rw [mem_Ico] at htI
          have hu : 1 ≤ u := by nlinarith
          have hu' : u ≤ i.val / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; omega)
          exact mem_Ico.mpr ⟨by rw [Nat.mul_div_cancel_left _ hp.pos]; exact hu,
            by rw [Nat.mul_div_cancel_left _ hp.pos]; exact Nat.lt_succ_of_le hu'⟩
        · intro t₁ ht₁ t₂ ht₂ heq
          rcases (mem_filter.mp ht₁).2 with ⟨u₁, rfl⟩
          rcases (mem_filter.mp ht₂).2 with ⟨u₂, rfl⟩
          rw [Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hp.pos] at heq
          rw [heq]
        · intro u hu
          rw [mem_Ico] at hu
          refine ⟨p * u, mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hp.pos hu.1, ?_⟩, dvd_mul_right p u⟩,
            Nat.mul_div_cancel_left u hp.pos⟩
          have hle : u ≤ i.val / p := by omega
          have hpu : p * u ≤ p * (i.val / p) := Nat.mul_le_mul_left p hle
          have hdiv : p * (i.val / p) ≤ i.val := Nat.mul_div_le i.val p
          omega
      exact hcard
    simp_rw [← Nat.cast_sum]
    have hsum_val :
        ∑ i : Fin (D + 1), poleCoeff M i *
          ((∑ t ∈ (Ico 1 (idx i)).filter (fun t => t % 1 = idx i % 1), t.factorization p : ℕ) : ℚ) =
        ∑ i : Fin (D + 1), poleCoeff M i * ((i.val / p : ℕ) : ℚ) :=
      sum_congr rfl fun i _ => by rw [hval i]
    rw [hsum_val]
    have hsum1 :
        ∑ i : Fin (D + 1), poleCoeff M i * ((i.val / p : ℕ) : ℚ) =
        ∑ i : Fin (D + 1), ∑ j ∈ univ.erase i,
          ((M.c i j + M.c j i : ℤ) : ℚ) * ((i.val / p : ℕ) : ℚ) / ((j.val : ℚ) - (i.val : ℚ)) := by
      refine sum_congr rfl fun i _ => ?_
      unfold poleCoeff; rw [Finset.sum_mul]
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
              refine sum_congr rfl fun i _ => by
                rw [← Finset.sum_add_distrib]; exact sum_congr rfl (hsplit i)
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
    rw [hswap]; congr 1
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
      unfold mass diag; rw [Int.cast_sum]
      refine Finset.sum_bij_ne_zero
        (fun d hd _ => ⟨d 0, by have := (hsupp d (mem_filter.mp hd).1).1; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _ _; exact mem_univ _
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
  rw [hQ, hBp, mul_neg, sub_neg_eq_add]
  unfold cornerDefect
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
    push_cast; field_simp [hdne]
    have hcast0 : (((d 0 : ℤ) % (p : ℤ) : ℤ) : ℚ) = ((d 0 % p : ℕ) : ℚ) := by exact_mod_cast rfl
    have hcast1 : (((d 1 : ℤ) % (p : ℤ) : ℤ) : ℚ) = ((d 1 % p : ℕ) : ℚ) := by exact_mod_cast rfl
    rw [hcast0, hcast1]
    have hsub_id : -((d 0 : ℚ) - (d 1 : ℚ)) + (p : ℚ) * (((d 0 / p : ℕ) : ℚ) - ((d 1 / p : ℕ) : ℚ)) =
        -(((d 0 % p : ℕ) : ℚ) - ((d 1 % p : ℕ) : ℚ)) := by linarith [ha0, ha1]
    rw [hsub_id]; ring
  rw [hsub1]; congr 1; symm
  refine Finset.sum_subset ?_ ?_
  · intro d hd
    rcases mem_filter.mp hd with ⟨hdS, hmne⟩
    exact mem_filter.mpr ⟨hdS, fun heq => hmne (by rw [heq])⟩
  · intro d hd hnot
    have hmeq : d 0 % p = d 1 % p := by
      by_contra hmne; exact hnot (mem_filter.mpr ⟨(mem_filter.mp hd).1, hmne⟩)
    have hcast0 : (((d 0 : ℤ) % (p : ℤ) : ℤ) : ℚ) = ((d 0 % p : ℕ) : ℚ) := by exact_mod_cast rfl
    have hcast1 : (((d 1 : ℤ) % (p : ℤ) : ℤ) : ℚ) = ((d 1 % p : ℕ) : ℚ) := by exact_mod_cast rfl
    rw [hcast0, hcast1, hmeq]; ring

/-- **Theorem 1.1(1) (total-order variant)**: if `P` has total order at least `ν ≥ 1` at `(1, 1)`,
partial degrees `≤ D`, and `p` is a prime with `p^2 > D`, then
`Q - p * B_p ∈ p^(⌊ν/p⌋ - 1) ℤ_(p)`. -/
theorem total_order_divisibility {p D ν : ℕ} (hp : p.Prime) (hpD : D < p ^ 2)
    (hν : 1 ≤ ν) (P : MvPolynomial (Fin 2) ℤ) (hord : HasCornerOrder ν P)
    (hsupp : ∀ d ∈ P.support, d 0 ≤ D ∧ d 1 ≤ D) :
    let hzero : MvPolynomial.eval (fun _ => (1 : ℤ)) P = 0 := hord.eval_one_eq_zero hν
    let M := polyToMatrix P D hsupp hzero
    MemLocPow p (ν / p - 1) ((mass M : ℚ) - (p : ℚ) * logCoeff M 1 p) := by
  intro hzero M
  rw [mass_sub_logCoeff_eq_cornerDefect hp hpD P hsupp hzero]
  exact cornerDefect_hasCornerOrder_memLocPow hp hord

/-- The symmetric Sondow polynomial `P(u,v) = ∑_{n=M}^U d_n [u(1-u)v(1-v)]^n`. -/
noncomputable def sondowPoly (M U : ℕ) (d : ℕ → ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ n ∈ Icc M U, C (d n) * (X 0 * (1 - X 0) * X 1 * (1 - X 1)) ^ n

lemma sondowPoly_factor {M U : ℕ} (d : ℕ → ℤ) :
    ∃ R : MvPolynomial (Fin 2) ℤ,
      sondowPoly M U d = (1 - X 0) ^ M * (1 - X 1) ^ M * R := by
  refine ⟨∑ n ∈ Icc M U, C (d n) * (X 0 ^ n * X 1 ^ n * (1 - X 0) ^ (n - M) * (1 - X 1) ^ (n - M)), ?_⟩
  unfold sondowPoly
  rw [Finset.mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hMn : M ≤ n := (mem_Icc.mp hn).1
  have h0_eq : (1 - X 0 : MvPolynomial (Fin 2) ℤ) ^ M * (1 - X 0) ^ (n - M) = (1 - X 0) ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hMn]
  have h1_eq : (1 - X 1 : MvPolynomial (Fin 2) ℤ) ^ M * (1 - X 1) ^ (n - M) = (1 - X 1) ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hMn]
  calc (C (d n) : MvPolynomial (Fin 2) ℤ) * (X 0 * (1 - X 0) * X 1 * (1 - X 1)) ^ n
      = (C (d n) : MvPolynomial (Fin 2) ℤ) * (X 0 ^ n * X 1 ^ n * (1 - X 0) ^ n * (1 - X 1) ^ n) := by
          rw [mul_pow, mul_pow, mul_pow]; ring
    _ = (C (d n) : MvPolynomial (Fin 2) ℤ) * (X 0 ^ n * X 1 ^ n *
          ((1 - X 0) ^ M * (1 - X 0) ^ (n - M)) *
          ((1 - X 1) ^ M * (1 - X 1) ^ (n - M))) := by rw [h0_eq, h1_eq]
    _ = _ := by ring

lemma sondowPoly_support {M U : ℕ} (d : ℕ → ℤ) :
    ∀ e ∈ (sondowPoly M U d).support, e 0 ≤ 2 * U ∧ e 1 ≤ 2 * U := by
  have hdeg_le : ∀ (k : Fin 2) (P : MvPolynomial (Fin 2) ℤ) (B : ℕ),
      (∀ e ∈ P.support, e k ≤ B) →
      ∀ (Q : MvPolynomial (Fin 2) ℤ) (B' : ℕ),
      (∀ e ∈ Q.support, e k ≤ B') →
      ∀ e ∈ (P * Q).support, e k ≤ B + B' := by
    intro k P B hP Q B' hQ e he
    have := MvPolynomial.support_mul P Q he
    rcases Finset.mem_add.mp this with ⟨a, ha, b, hb, rfl⟩
    exact Nat.add_le_add (hP a ha) (hQ b hb)
  have hpow_le : ∀ (k : Fin 2) (P : MvPolynomial (Fin 2) ℤ) (B : ℕ),
      (∀ e ∈ P.support, e k ≤ B) →
      ∀ n : ℕ, ∀ e ∈ (P ^ n).support, e k ≤ n * B := by
    intro k P B hP n
    have hmem_one : ∀ e, e ∈ ((1 : MvPolynomial (Fin 2) ℤ)).support → e = 0 := by
      intro e he
      rw [MvPolynomial.mem_support_iff, show (1 : MvPolynomial (Fin 2) ℤ) = monomial 0 1 by simp,
        MvPolynomial.coeff_monomial] at he
      by_contra h; exact he (by simp [h])
    have hmem_X : ∀ (i : Fin 2) e, e ∈ (X i : MvPolynomial (Fin 2) ℤ).support → e = Finsupp.single i 1 := by
      intro i e he
      rw [MvPolynomial.mem_support_iff, X, MvPolynomial.coeff_monomial] at he
      by_contra h; exact he (by simp [h])
    induction n with
    | zero =>
      intro e he
      simp only [pow_zero] at he
      simp [hmem_one e he]
    | succ n ih =>
      intro e he
      rw [pow_succ'] at he
      have := hdeg_le k P B hP (P ^ n) (n * B) ih e he
      linarith
  have hbase : ∀ k : Fin 2, ∀ e ∈ (X 0 * (1 - X 0) * X 1 * (1 - X 1) : MvPolynomial (Fin 2) ℤ).support,
      e k ≤ 2 := by
    intro k
    have hmem_one : ∀ e, e ∈ ((1 : MvPolynomial (Fin 2) ℤ)).support → e = 0 := by
      intro e he
      rw [MvPolynomial.mem_support_iff, show (1 : MvPolynomial (Fin 2) ℤ) = monomial 0 1 by simp,
        MvPolynomial.coeff_monomial] at he
      by_contra h; exact he (by simp [h])
    have hX : ∀ i : Fin 2, ∀ e ∈ (X i : MvPolynomial (Fin 2) ℤ).support, e k ≤ if i = k then 1 else 0 := by
      intro i e he
      rw [MvPolynomial.mem_support_iff, X, MvPolynomial.coeff_monomial] at he
      have heq : e = Finsupp.single i 1 := by by_contra h; exact he (by simp [h])
      subst heq
      by_cases h : i = k <;> simp [h, Finsupp.single_apply]
    have h1X : ∀ i : Fin 2, ∀ e ∈ (1 - X i : MvPolynomial (Fin 2) ℤ).support, e k ≤ if i = k then 1 else 0 := by
      intro i e he
      rw [sub_eq_add_neg] at he
      rcases mem_union.mp (MvPolynomial.support_add he) with h1 | h2
      · simp [hmem_one e h1]
      · rw [MvPolynomial.support_neg] at h2; exact hX i e h2
    intro e he
    have h01 := hdeg_le k _ _ (hX 0) _ _ (h1X 0)
    have h02 := hdeg_le k _ _ (hX 1) _ _ (h1X 1)
    have h03 := hdeg_le k _ _ h01 _ _ h02
    have hrew : (X 0 * (1 - X 0) * X 1 * (1 - X 1) : MvPolynomial (Fin 2) ℤ) =
        (X 0 * (1 - X 0)) * (X 1 * (1 - X 1)) := by ring
    rw [hrew] at he
    have := h03 e he
    fin_cases k <;> simp at this ⊢ <;> omega
  intro e he
  have hmem_term : ∃ n ∈ Icc M U,
      e ∈ ((C (d n) : MvPolynomial (Fin 2) ℤ) * (X 0 * (1 - X 0) * X 1 * (1 - X 1)) ^ n).support := by
    by_contra hnone; push Not at hnone
    have hc : (sondowPoly M U d).coeff e = 0 := by
      unfold sondowPoly
      rw [MvPolynomial.coeff_sum]
      exact Finset.sum_eq_zero fun n hn => MvPolynomial.notMem_support_iff.mp (hnone n hn)
    exact (MvPolynomial.mem_support_iff.mp he) hc
  rcases hmem_term with ⟨n, hn, he'⟩
  have hnU : n ≤ U := (mem_Icc.mp hn).2
  have hsub : ((C (d n) : MvPolynomial (Fin 2) ℤ) * (X 0 * (1 - X 0) * X 1 * (1 - X 1)) ^ n).support ⊆
      ((X 0 * (1 - X 0) * X 1 * (1 - X 1) : MvPolynomial (Fin 2) ℤ) ^ n).support := fun x hx => by
    rw [MvPolynomial.mem_support_iff] at hx ⊢
    intro h0; apply hx; rw [MvPolynomial.coeff_C_mul, h0, mul_zero]
  have he'' := hsub he'
  exact ⟨(hpow_le 0 _ 2 (hbase 0) n e he'').trans (by omega),
         (hpow_le 1 _ 2 (hbase 1) n e he'').trans (by omega)⟩

lemma sondowPoly_eval_one {M U : ℕ} (hM : 1 ≤ M) (d : ℕ → ℤ) :
    MvPolynomial.eval (fun _ => (1 : ℤ)) (sondowPoly M U d) = 0 := by
  rcases sondowPoly_factor (M := M) (U := U) d with ⟨R, hR⟩
  rw [hR]; exact (HasCornerOrder.mono (by omega : 1 ≤ M + M) R).eval_one_eq_zero le_rfl

/-- **Theorem 1.1(2) (divisibility half)**: for the symmetric Sondow family
`P(u,v) = ∑_{n=M}^U d_n [u(1-u)v(1-v)]^n`, exact logarithmic cancellation implies
`∏_{√(2U) < p ≤ M} p^(2⌊M/p⌋) ∣ |Q|`. -/
theorem sondow_symmetric_divisibility {M U : ℕ} (hM : 1 ≤ M) (d : ℕ → ℤ)
    (hcancel : ∀ p : ℕ, p.Prime →
      logCoeff (polyToMatrix (sondowPoly M U d) (2 * U) (sondowPoly_support d)
        (sondowPoly_eval_one hM d)) 1 p = 0) :
    let Mat := polyToMatrix (sondowPoly M U d) (2 * U) (sondowPoly_support d)
      (sondowPoly_eval_one hM d)
    (∏ p ∈ (Icc 1 M).filter (fun p => p.Prime ∧ 2 * U < p ^ 2), p ^ (2 * (M / p))) ∣
      (mass Mat).natAbs := by
  intro Mat
  set S := (Icc 1 M).filter (fun p => p.Prime ∧ 2 * U < p ^ 2)
  have hprod_dvd : ∀ (T : Finset ℕ),
      (∀ p ∈ T, p.Prime ∧ 2 * U < p ^ 2) →
      (∏ p ∈ T, p ^ (2 * (M / p))) ∣ (mass Mat).natAbs := by
    intro T
    classical
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert p T hpT ih =>
      intro hT
      rw [Finset.prod_insert hpT]
      have hp : p.Prime := (hT p (mem_insert_self _ _)).1
      have hpU : 2 * U < p ^ 2 := (hT p (mem_insert_self _ _)).2
      have hpdvd : p ^ (2 * (M / p)) ∣ (mass Mat).natAbs := by
        rcases sondowPoly_factor (M := M) (U := U) d with ⟨R, hR⟩
        have hmem := corner_zero_divisibility (a := M) (b := M) (D := 2 * U) hp hpU R (by omega)
          (by rw [← hR]; exact sondowPoly_support d)
        have hBp0 : logCoeff Mat 1 p = 0 := hcancel p hp
        have hQmem : MemLocPow p (2 * (M / p)) (mass Mat : ℚ) := by
          have h1 : (mass Mat : ℚ) - (p : ℚ) * logCoeff Mat 1 p = (mass Mat : ℚ) := by
            rw [hBp0, mul_zero, sub_zero]
          rw [show 2 * (M / p) = M / p + M / p by ring]
          rw [← h1]
          have hMat_eq : polyToMatrix ((1 - X 0) ^ M * (1 - X 1) ^ M * R) (2 * U)
              (by rw [← hR]; exact sondowPoly_support d)
              ((HasCornerOrder.mono (by omega : 1 ≤ M + M) R).eval_one_eq_zero le_rfl) = Mat := by
            simp only [Mat, polyToMatrix, hR]
          exact hMat_eq ▸ hmem
        have hdvd_z : (p : ℤ) ^ (2 * (M / p)) ∣ mass Mat := MemLocPow.int_dvd_of_memLocPow hp hQmem
        have : ((p ^ (2 * (M / p)) : ℕ) : ℤ) ∣ mass Mat := by exact_mod_cast hdvd_z
        exact Int.natCast_dvd.mp this
      have hcop : Nat.Coprime (p ^ (2 * (M / p))) (∏ q ∈ T, q ^ (2 * (M / q))) :=
        Nat.Coprime.prod_right fun q hq => by
          have hq' : q.Prime := (hT q (mem_insert_of_mem hq)).1
          have hne : p ≠ q := fun h => hpT (h ▸ hq)
          exact ((Nat.coprime_primes hp hq').mpr hne).pow _ _
      exact hcop.mul_dvd_of_dvd_of_dvd hpdvd (ih fun q hq => hT q (mem_insert_of_mem hq))
  exact hprod_dvd S fun p hp => (mem_filter.mp hp).2

/-- **Mass bound for the symmetric Sondow family**:
`mass (polyToMatrix (sondowPoly M U d) ...) = ∑_{n=M}^U d_n * C(2n, n)`. -/
lemma sondowPoly_mass {M U : ℕ} (hM : 1 ≤ M) (d : ℕ → ℤ) :
    mass (polyToMatrix (sondowPoly M U d) (2 * U) (sondowPoly_support d)
      (sondowPoly_eval_one hM d)) =
      ∑ n ∈ Icc M U, d n * ((2 * n).choose n : ℤ) := by
  have hmem_one : ∀ e, e ∈ ((1 : MvPolynomial (Fin 2) ℤ)).support → e = 0 := by
    intro e he
    rw [MvPolynomial.mem_support_iff, show (1 : MvPolynomial (Fin 2) ℤ) = monomial 0 1 by simp,
      MvPolynomial.coeff_monomial] at he
    by_contra h; exact he (by simp [h])
  have hmem_X : ∀ (i : Fin 2) e, e ∈ (X i : MvPolynomial (Fin 2) ℤ).support → e = Finsupp.single i 1 := by
    intro i e he
    rw [MvPolynomial.mem_support_iff, X, MvPolynomial.coeff_monomial] at he
    by_contra h; exact he (by simp [h])
  have hvar_zero : ∀ {k j : Fin 2}, j ≠ k → ∀ (n : ℕ) {e : Fin 2 →₀ ℕ}, e j ≠ 0 →
      ((X k * (1 - X k) : MvPolynomial (Fin 2) ℤ) ^ n).coeff e = 0 := by
    intro k j hjk n e he
    have hsupp : ∀ m : ℕ, ∀ x ∈ ((X k * (1 - X k) : MvPolynomial (Fin 2) ℤ) ^ m).support, x j = 0 := by
      have hbase : ∀ x ∈ (X k * (1 - X k) : MvPolynomial (Fin 2) ℤ).support, x j = 0 := by
        intro x hx
        have heq : (X k * (1 - X k) : MvPolynomial (Fin 2) ℤ) = X k + -(X k * X k) := by ring
        rw [heq] at hx
        rcases mem_union.mp (MvPolynomial.support_add hx) with h1 | h2
        · rw [hmem_X k x h1]; simp [Finsupp.single_eq_of_ne hjk]
        · rw [MvPolynomial.support_neg] at h2
          rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2) with ⟨u, hu, v, hv, rfl⟩
          simp [hmem_X k u hu, hmem_X k v hv, Finsupp.single_eq_of_ne hjk]
      intro m
      induction m with
      | zero => intro x hx; simp only [pow_zero] at hx; simp [hmem_one x hx]
      | succ m ih =>
        intro x hx; rw [pow_succ'] at hx
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hx) with ⟨u, hu, v, hv, rfl⟩
        simp [hbase u hu, ih v hv]
    exact MvPolynomial.notMem_support_iff.mp fun h => he (hsupp n e h)
  have hdiag_term : ∀ n : ℕ, n ≤ U →
      ∑ i ∈ range (2 * U + 1),
        ((X 0 * (1 - X 0) * X 1 * (1 - X 1) : MvPolynomial (Fin 2) ℤ) ^ n).coeff
          (Finsupp.single 0 i + Finsupp.single 1 i) =
      ((2 * n).choose n : ℤ) := by
    intro n hnU
    have hcoeff_1d : ∀ (i : ℕ),
        ((X 0 * (1 - X 0) * X 1 * (1 - X 1) : MvPolynomial (Fin 2) ℤ) ^ n).coeff
          (Finsupp.single 0 i + Finsupp.single 1 i) =
        ((X 0 * (1 - X 0) : MvPolynomial (Fin 2) ℤ) ^ n).coeff (Finsupp.single 0 i) *
        ((X 1 * (1 - X 1) : MvPolynomial (Fin 2) ℤ) ^ n).coeff (Finsupp.single 1 i) := by
      intro i
      rw [show (X 0 * (1 - X 0) * X 1 * (1 - X 1) : MvPolynomial (Fin 2) ℤ) ^ n =
          (X 0 * (1 - X 0)) ^ n * (X 1 * (1 - X 1)) ^ n by rw [← mul_pow]; congr 1; ring]
      rw [MvPolynomial.coeff_mul]
      rw [Finset.sum_eq_single (Finsupp.single 0 i, Finsupp.single 1 i)]
      · intro ⟨a, b⟩ hab hne
        rw [HasAntidiagonal.mem_antidiagonal] at hab
        by_cases h0 : a 1 = 0
        · by_cases h1 : b 0 = 0
          · exfalso; apply hne
            have ha0 : a 0 = i := by
              have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hab
              simp [Finsupp.single_apply, h1] at this; exact this
            have hb1 : b 1 = i := by
              have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hab
              simp [Finsupp.single_apply, h0] at this; exact this
            exact Prod.ext
              (by ext k; fin_cases k <;> simp [Finsupp.single_apply, ha0, h0])
              (by ext k; fin_cases k <;> simp [Finsupp.single_apply, hb1, h1])
          · rw [hvar_zero (by decide : (0 : Fin 2) ≠ 1) n h1, mul_zero]
        · rw [hvar_zero (by decide : (1 : Fin 2) ≠ 0) n h0, zero_mul]
      · intro hnot
        have : (Finsupp.single (0 : Fin 2) i, Finsupp.single (1 : Fin 2) i) ∈
            HasAntidiagonal.antidiagonal (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) i) :=
          HasAntidiagonal.mem_antidiagonal.mpr rfl
        exact absurd this hnot
    have hcoeff_single : ∀ (k : Fin 2) (i : ℕ),
        ((X k * (1 - X k) : MvPolynomial (Fin 2) ℤ) ^ n).coeff (Finsupp.single k i) =
        if n ≤ i ∧ i ≤ 2 * n then (-1 : ℤ) ^ (i - n) * (n.choose (i - n) : ℤ) else 0 := by
      intro k i
      rw [mul_pow, sub_eq_add_neg, add_pow, Finset.mul_sum, MvPolynomial.coeff_sum]
      have hterm : ∀ m ∈ range (n + 1),
          (X k ^ n * ((1 : MvPolynomial (Fin 2) ℤ) ^ m * (-X k) ^ (n - m) *
            ((n.choose m : ℕ) : MvPolynomial (Fin 2) ℤ))).coeff
            (Finsupp.single k i) =
          if n + (n - m) = i then (-1 : ℤ) ^ (n - m) * (n.choose (n - m) : ℤ) else 0 := by
        intro m hm
        have hmn : m ≤ n := by have := mem_range.mp hm; omega
        simp only [one_pow, one_mul]
        rw [show X k ^ n * ((-X k) ^ (n - m) * (n.choose m : MvPolynomial (Fin 2) ℤ)) =
            C ((-1 : ℤ) ^ (n - m) * (n.choose (n - m) : ℤ)) * X k ^ (n + (n - m)) by
          rw [neg_eq_neg_one_mul, mul_pow, pow_add, Nat.choose_symm hmn]; simp [map_mul, map_pow]; ring]
        rw [MvPolynomial.coeff_C_mul, X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        by_cases heq : n + (n - m) = i
        · have hs : Finsupp.single k (n + (n - m)) = Finsupp.single k i := by rw [heq]
          simp [heq, hs]
        · have hs : Finsupp.single k (n + (n - m)) ≠ Finsupp.single k i := fun h =>
            heq (by have := congrArg (fun f : Fin 2 →₀ ℕ => f k) h; simpa using this)
          simp only [if_neg heq, if_neg hs.symm, mul_zero]
      rw [sum_congr rfl hterm]
      by_cases hi : n ≤ i ∧ i ≤ 2 * n
      · rw [if_pos hi, Finset.sum_eq_single (2 * n - i)]
        · have hsub : n - (2 * n - i) = i - n := by omega
          have hadd : n + (i - n) = i := by omega
          rw [if_pos (by omega), hsub]
        · intro m hm hne
          have hmn : m ≤ n := by have := mem_range.mp hm; omega
          exact if_neg (by omega)
        · intro hnot
          exact absurd (mem_range.mpr (by omega)) hnot
      · rw [if_neg hi]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hmn : m ≤ n := by have := mem_range.mp hm; omega
        exact if_neg (by omega)
    simp_rw [hcoeff_1d, hcoeff_single]
    calc ∑ i ∈ range (2 * U + 1),
            (if n ≤ i ∧ i ≤ 2 * n then (-1 : ℤ) ^ (i - n) * (n.choose (i - n) : ℤ) else 0) *
            (if n ≤ i ∧ i ≤ 2 * n then (-1 : ℤ) ^ (i - n) * (n.choose (i - n) : ℤ) else 0)
        = ∑ i ∈ Icc n (2 * n), (n.choose (i - n) : ℤ) ^ 2 := by
            trans ∑ i ∈ Icc n (2 * n),
                (if n ≤ i ∧ i ≤ 2 * n then (-1 : ℤ) ^ (i - n) * (n.choose (i - n) : ℤ) else 0) *
                (if n ≤ i ∧ i ≤ 2 * n then (-1 : ℤ) ^ (i - n) * (n.choose (i - n) : ℤ) else 0)
            · symm
              refine Finset.sum_subset (by intro i hi; rw [mem_Icc] at hi; simp [mem_range]; omega)
                (fun i _ hi => by rw [mem_Icc] at hi; simp [hi])
            · refine sum_congr rfl fun i hi => ?_
              rw [mem_Icc] at hi
              rw [if_pos hi]
              have hsq : ((-1 : ℤ) ^ (i - n)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
              calc ((-1 : ℤ) ^ (i - n) * (n.choose (i - n) : ℤ)) *
                    ((-1 : ℤ) ^ (i - n) * (n.choose (i - n) : ℤ))
                  = ((-1 : ℤ) ^ (i - n)) ^ 2 * (n.choose (i - n) : ℤ) ^ 2 := by ring
                _ = (n.choose (i - n) : ℤ) ^ 2 := by rw [hsq, one_mul]
      _ = ∑ j ∈ range (n + 1), (n.choose j : ℤ) ^ 2 := by
            refine Finset.sum_bij (fun i _ => i - n) ?_ ?_ ?_ ?_
            · intro i hi; rw [mem_Icc] at hi; exact mem_range.mpr (by omega)
            · intro i₁ hi₁ i₂ hi₂ heq; rw [mem_Icc] at hi₁ hi₂; omega
            · intro j hj; exact ⟨j + n, mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩, by omega⟩
            · intro _ _; rfl
      _ = ((2 * n).choose n : ℤ) := by
            have hv : ∑ j ∈ range (n + 1), n.choose j * n.choose (n - j) = (2 * n).choose n := by
              have := Nat.add_choose_eq n n n
              rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => n.choose i * n.choose j)] at this
              rw [← two_mul] at this; exact this.symm
            calc ∑ j ∈ range (n + 1), (n.choose j : ℤ) ^ 2
                = ∑ j ∈ range (n + 1), ((n.choose j * n.choose (n - j) : ℕ) : ℤ) := by
                    refine sum_congr rfl fun j hj => ?_
                    have hjn : j ≤ n := by have := mem_range.mp hj; omega
                    rw [Nat.choose_symm hjn]; push_cast; ring
              _ = ((2 * n).choose n : ℤ) := by exact_mod_cast hv
  unfold mass diag polyToMatrix
  simp_rw [sondowPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [← Finset.mul_sum]
  have hnU : n ≤ U := (mem_Icc.mp hn).2
  have hsum_eq : ∑ i : Fin (2 * U + 1),
      ((X 0 * (1 - X 0) * X 1 * (1 - X 1) : MvPolynomial (Fin 2) ℤ) ^ n).coeff
        (Finsupp.single 0 i.val + Finsupp.single 1 i.val) =
      ∑ i ∈ range (2 * U + 1),
        ((X 0 * (1 - X 0) * X 1 * (1 - X 1) : MvPolynomial (Fin 2) ℤ) ^ n).coeff
          (Finsupp.single 0 i + Finsupp.single 1 i) :=
    Fin.sum_univ_eq_sum_range (fun i =>
      ((X 0 * (1 - X 0) * X 1 * (1 - X 1) : MvPolynomial (Fin 2) ℤ) ^ n).coeff
        (Finsupp.single 0 i + Finsupp.single 1 i)) (2 * U + 1)
  rw [hsum_eq, hdiag_term n hnU]

/-- **Theorem 1.1(2) (asymptotic vanishing)**: for any fixed `C ≥ 1` and `c > 0`,
there exists `M₀` such that whenever `M ≥ M₀`, `M ≤ U ≤ C * M`, and `|d_n| ≤ exp(c * M)`
for all `n ∈ [M, U]`, exact logarithmic cancellation forces `Q = 0`. -/
theorem sondow_symmetric_vanishing (C c : ℝ) (hC : 1 ≤ C) (hc : 0 < c) :
    ∃ M₀ : ℕ, ∀ (M U : ℕ) (hM1 : 1 ≤ M) (d : ℕ → ℤ),
      M₀ ≤ M → M ≤ U → (U : ℝ) ≤ C * M →
      (∀ n ∈ Icc M U, |(d n : ℝ)| ≤ Real.exp (c * M)) →
      (∀ p : ℕ, p.Prime →
        logCoeff (polyToMatrix (sondowPoly M U d) (2 * U) (sondowPoly_support d)
          (sondowPoly_eval_one hM1 d)) 1 p = 0) →
      mass (polyToMatrix (sondowPoly M U d) (2 * U) (sondowPoly_support d)
        (sondowPoly_eval_one hM1 d)) = 0 := by
  let K : ℝ := 2 * Real.log (2 * C) + 52 + 2 * C * Real.log 4 + c + 1
  refine ⟨max 4 (Nat.ceil (Real.exp K) + 1), fun M U hM1 d hM hMU hUC hd hcancel => ?_⟩
  have hM4 : 4 ≤ M := le_trans (le_max_left _ _) hM
  have hMexp : Real.exp K < (M : ℝ) := by
    have : Nat.ceil (Real.exp K) + 1 ≤ M := le_trans (le_max_right _ _) hM
    have h1 := Nat.le_ceil (Real.exp K)
    have h2 : (Nat.ceil (Real.exp K) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast this
    linarith
  have hlogM_gt : K < Real.log (M : ℝ) := by
    calc K = Real.log (Real.exp K) := (Real.log_exp K).symm
      _ < Real.log (M : ℝ) := Real.log_lt_log (Real.exp_pos K) hMexp
  set Mat := polyToMatrix (sondowPoly M U d) (2 * U) (sondowPoly_support d)
    (sondowPoly_eval_one hM1 d)
  by_contra hQne
  have hQpos : (1 : ℝ) ≤ |(mass Mat : ℝ)| := by
    have h1 : 1 ≤ (mass Mat).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hQne)
    have h2 : (1 : ℝ) ≤ ((mass Mat).natAbs : ℝ) := by exact_mod_cast h1
    have hna : ((mass Mat).natAbs : ℝ) = |(mass Mat : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; simp
    linarith [h2, hna]
  have hQup : Real.log |(mass Mat : ℝ)| ≤ Real.log (U + 1 : ℝ) + U * Real.log 4 + c * M := by
    have hmass_eq := sondowPoly_mass (M := M) (U := U) hM1 d
    have habs : |(mass Mat : ℝ)| ≤ (U + 1 : ℝ) * (4 : ℝ) ^ U * Real.exp (c * M) := by
      have : (mass Mat : ℝ) = ∑ n ∈ Icc M U, (d n : ℝ) * ((2 * n).choose n : ℝ) := by
        exact_mod_cast hmass_eq
      rw [this]
      calc |∑ n ∈ Icc M U, (d n : ℝ) * ((2 * n).choose n : ℝ)|
          ≤ ∑ n ∈ Icc M U, |(d n : ℝ) * ((2 * n).choose n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Icc M U, Real.exp (c * M) * (4 : ℝ) ^ U := by
              refine Finset.sum_le_sum fun n hn => ?_
              rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ ((2 * n).choose n : ℝ) by positivity)]
              refine mul_le_mul (hd n hn) ?_ (Nat.cast_nonneg _) (Real.exp_pos _).le
              have hch : (2 * n).choose n ≤ 2 ^ (2 * n) := Nat.choose_le_two_pow _ _
              have hpow : 2 ^ (2 * n) ≤ 4 ^ U := by
                rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
                exact Nat.pow_le_pow_right (by norm_num) (mem_Icc.mp hn).2
              exact_mod_cast hch.trans hpow
        _ = ((Icc M U).card : ℝ) * (Real.exp (c * M) * (4 : ℝ) ^ U) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (U + 1 : ℝ) * (4 : ℝ) ^ U * Real.exp (c * M) := by
              have hcard : ((Icc M U).card : ℝ) ≤ (U + 1 : ℝ) := by
                rw [Nat.card_Icc]; exact_mod_cast (by omega : U + 1 - M ≤ U + 1)
              have hpos : 0 ≤ Real.exp (c * M) * (4 : ℝ) ^ U := by positivity
              nlinarith
    have hlog := Real.log_le_log (by linarith) habs
    have h1 : Real.log ((U + 1 : ℝ) * (4 : ℝ) ^ U * Real.exp (c * M)) =
        Real.log (U + 1 : ℝ) + U * Real.log 4 + c * M := by
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_exp]
    linarith
  have hdvd := sondow_symmetric_divisibility (M := M) (U := U) hM1 d hcancel
  set S := (Icc 1 M).filter (fun p => p.Prime ∧ 2 * U < p ^ 2)
  have hprod_le : (∏ p ∈ S, (p : ℝ) ^ (2 * (M / p))) ≤ |(mass Mat : ℝ)| := by
    have h1 : (∏ p ∈ S, p ^ (2 * (M / p))) ≤ (mass Mat).natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hQne)) hdvd
    have hcast : ((∏ p ∈ S, p ^ (2 * (M / p)) : ℕ) : ℝ) ≤ ((mass Mat).natAbs : ℝ) := by
      exact_mod_cast h1
    have hna : ((mass Mat).natAbs : ℝ) = |(mass Mat : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; simp
    simpa [Nat.cast_prod, hna] using hcast
  have hQlow_sum : ∑ p ∈ S, ((2 * (M / p) : ℕ) : ℝ) * Real.log (p : ℝ) ≤ Real.log |(mass Mat : ℝ)| := by
    have hpos : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) ^ (2 * (M / p)) :=
      Finset.prod_pos fun p hp => by
        have hp' : 0 < p := (mem_filter.mp hp).2.1.pos; positivity
    have hlog := Real.log_le_log hpos hprod_le
    rw [Real.log_prod fun p hp => by
      have hp' : 0 < p := (mem_filter.mp hp).2.1.pos; positivity] at hlog
    simpa only [Real.log_pow] using hlog
  have hfloor : ∑ p ∈ S, ((2 * (M / p) : ℕ) : ℝ) * Real.log (p : ℝ) ≥
      2 * (M : ℝ) * (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) - 10 * (M : ℝ) := by
    have hsub : ∑ p ∈ S, (2 * (M : ℝ) / (p : ℝ) - 2) * Real.log (p : ℝ) ≤
        ∑ p ∈ S, ((2 * (M / p) : ℕ) : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp' : p.Prime := (mem_filter.mp hp).2.1
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)
      refine mul_le_mul_of_nonneg_right ?_ hlogp
      have hdiv : (M : ℝ) / (p : ℝ) - 1 ≤ (M / p : ℕ) := by
        have hlt : M % p < p := Nat.mod_lt M hp'.pos
        have hmod := Nat.div_add_mod M p
        have h1 : (M : ℝ) ≤ (p : ℝ) * (M / p : ℕ) + (p : ℝ) := by
          have : M ≤ p * (M / p) + p := by omega
          exact_mod_cast this
        have hpr : (0 : ℝ) < p := by exact_mod_cast hp'.pos
        have := (div_le_iff₀ hpr).mpr (by linarith : (M : ℝ) ≤ ((M / p : ℕ) + 1) * (p : ℝ))
        linarith
      push_cast; rw [mul_div_assoc]; linarith
    have htheta : ∑ p ∈ S, Real.log (p : ℝ) ≤ 5 * (M : ℝ) := by
      have h1 : ∑ p ∈ S, Real.log (p : ℝ) ≤
          ∑ p ∈ (Icc 1 M).filter Nat.Prime, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩)
          (fun p hp _ => Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le))
      have h2 : ∑ p ∈ (Icc 1 M).filter Nat.Prime, Real.log (p : ℝ) ≤ Real.log (Nat.lcmUpto M : ℝ) := by
        rw [← Chebyshev.psi_eq_log_lcmUpto]
        have hth : ∑ p ∈ (Icc 1 M).filter Nat.Prime, Real.log (p : ℝ) = Chebyshev.theta (M : ℝ) := by
          unfold Chebyshev.theta
          congr 1; ext p; simp only [mem_filter, mem_Icc, Finset.mem_Ioc, Nat.floor_natCast]
          exact ⟨fun ⟨⟨_, hle⟩, hp⟩ => ⟨⟨hp.pos, hle⟩, hp⟩,
            fun ⟨⟨_, hle⟩, hp⟩ => ⟨⟨hp.one_lt.le, hle⟩, hp⟩⟩
        rw [hth]; exact Chebyshev.theta_le_psi (M : ℝ)
      linarith [h1, h2, log_lcmUpto_le_five_mul M]
    have hexpand : ∑ p ∈ S, (2 * (M : ℝ) / (p : ℝ) - 2) * Real.log (p : ℝ) =
        2 * (M : ℝ) * (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) - 2 * ∑ p ∈ S, Real.log (p : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact sum_congr rfl fun p _ => by ring
    linarith [hsub, hexpand, htheta]
  have hsqrt_ge : (2 : ℝ) ≤ Real.sqrt (2 * (U : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (4 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (le_trans hM4 hMU)
    linarith
  have hmert_M := abs_sum_log_div_prime_sub_log_real (x := (M : ℝ)) (by exact_mod_cast (by omega : 2 ≤ M))
  have hmert_s := abs_sum_log_div_prime_sub_log_real (x := Real.sqrt (2 * (U : ℝ))) hsqrt_ge
  have hM_primes : ⌊(M : ℝ)⌋₊.primesLE = (Icc 1 M).filter Nat.Prime := by
    ext p; simp only [Nat.floor_natCast, Nat.mem_primesLE, mem_filter, mem_Icc]
    exact ⟨fun ⟨hle, hp⟩ => ⟨⟨hp.one_lt.le, hle⟩, hp⟩, fun ⟨⟨_, hle⟩, hp⟩ => ⟨hle, hp⟩⟩
  have hs_primes : ⌊Real.sqrt (2 * (U : ℝ))⌋₊.primesLE =
      (Icc 1 ⌊Real.sqrt (2 * (U : ℝ))⌋₊).filter Nat.Prime := by
    ext p; simp only [Nat.mem_primesLE, mem_filter, mem_Icc]
    exact ⟨fun ⟨hle, hp⟩ => ⟨⟨hp.one_lt.le, hle⟩, hp⟩, fun ⟨⟨_, hle⟩, hp⟩ => ⟨hle, hp⟩⟩
  have hmert_M' : Real.log (M : ℝ) - 10 ≤
      ∑ p ∈ (Icc 1 M).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    rw [hM_primes] at hmert_M; linarith [(abs_le.mp hmert_M).1]
  have hmert_s' : ∑ p ∈ (Icc 1 ⌊Real.sqrt (2 * (U : ℝ))⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      Real.log (Real.sqrt (2 * (U : ℝ))) + 10 := by
    rw [hs_primes] at hmert_s; linarith [(abs_le.mp hmert_s).2]
  have hlog_sqrt : Real.log (Real.sqrt (2 * (U : ℝ))) ≤ (Real.log (2 * C) + Real.log (M : ℝ)) / 2 := by
    rw [Real.log_sqrt (by positivity)]
    have h2U : 2 * (U : ℝ) ≤ (2 * C) * (M : ℝ) := by linarith
    have h2U_pos : (0 : ℝ) < 2 * (U : ℝ) := by exact_mod_cast (by omega : 0 < 2 * U)
    have hl := Real.log_le_log h2U_pos h2U
    rw [Real.log_mul (by linarith : (2 * C : ℝ) ≠ 0) (by exact_mod_cast (by omega : 0 < M).ne')] at hl
    linarith
  have hS_ge : (Real.log (M : ℝ) - Real.log (2 * C)) / 2 - 20 ≤
      ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) := by
    have hsplit : (Icc 1 M).filter Nat.Prime =
        S ∪ (Icc 1 M).filter (fun p => p.Prime ∧ p ^ 2 ≤ 2 * U) := by
      ext p; simp only [S, mem_filter, mem_union]; constructor
      · rintro ⟨hpI, hpP⟩
        by_cases h : 2 * U < p ^ 2
        · left; exact ⟨hpI, hpP, h⟩
        · right; exact ⟨hpI, hpP, by omega⟩
      · rintro (⟨hpI, hpP, _⟩ | ⟨hpI, hpP, _⟩) <;> exact ⟨hpI, hpP⟩
    have hdisj : Disjoint S ((Icc 1 M).filter (fun p => p.Prime ∧ p ^ 2 ≤ 2 * U)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have := (mem_filter.mp hp1).2.2
      have := (mem_filter.mp hp2).2.2
      omega
    have hsub : (Icc 1 M).filter (fun p => p.Prime ∧ p ^ 2 ≤ 2 * U) ⊆
        (Icc 1 ⌊Real.sqrt (2 * (U : ℝ))⌋₊).filter Nat.Prime := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpI, hpP, hsq⟩
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hpI).1, ?_⟩, hpP⟩
      refine Nat.le_floor ?_
      rw [Real.le_sqrt (Nat.cast_nonneg p) (by positivity)]
      exact_mod_cast hsq
    have hle_sum : ∑ p ∈ (Icc 1 M).filter (fun p => p.Prime ∧ p ^ 2 ≤ 2 * U),
        Real.log (p : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (Icc 1 ⌊Real.sqrt (2 * (U : ℝ))⌋₊).filter Nat.Prime,
        Real.log (p : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
        div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)) (Nat.cast_nonneg _)
    have hsum_eq : ∑ p ∈ (Icc 1 M).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) =
        (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) +
        ∑ p ∈ (Icc 1 M).filter (fun p => p.Prime ∧ p ^ 2 ≤ 2 * U), Real.log (p : ℝ) / (p : ℝ) := by
      rw [hsplit, Finset.sum_union hdisj]
    linarith [hsum_eq, hle_sum, hmert_M', hmert_s', hlog_sqrt]
  -- Compare lower and upper bounds on `log |Q|`
  have hlogU1 : Real.log (U + 1 : ℝ) ≤ 2 * (M : ℝ) + Real.log (2 * C) := by
    have hU1 : (U + 1 : ℝ) ≤ (2 * C) * (M : ℝ) := by
      have : (1 : ℝ) ≤ C * M := by nlinarith [show (1 : ℝ) ≤ M by exact_mod_cast (by omega : 1 ≤ M)]
      linarith
    have h1 := Real.log_le_log (by positivity) hU1
    rw [Real.log_mul (by positivity) (by positivity)] at h1
    have h2 : Real.log (M : ℝ) ≤ (M : ℝ) := by
      have := log_le_sqrt (by positivity : (0 : ℝ) < M)
      have hsq : Real.sqrt (M : ℝ) ≤ (M : ℝ) := by
        rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith [show (1 : ℝ) ≤ M by exact_mod_cast (by omega : 1 ≤ M)]⟩
      linarith
    linarith
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hcontra : (M : ℝ) * (Real.log (M : ℝ) - Real.log (2 * C) - 50) ≤
      (M : ℝ) * (2 + 2 * C * Real.log 4 + c) + Real.log (2 * C) := by
    have h1 : (M : ℝ) * (Real.log (M : ℝ) - Real.log (2 * C) - 50) ≤ Real.log |(mass Mat : ℝ)| := by
      have hm := mul_le_mul_of_nonneg_left hS_ge (by positivity : (0 : ℝ) ≤ 2 * M)
      have heq : 2 * (M : ℝ) * ((Real.log (M : ℝ) - Real.log (2 * C)) / 2 - 20) - 10 * (M : ℝ) =
          (M : ℝ) * (Real.log (M : ℝ) - Real.log (2 * C) - 50) := by ring
      linarith [hQlow_sum, hfloor, hm, heq]
    have h2 : Real.log |(mass Mat : ℝ)| ≤ (M : ℝ) * (2 + 2 * C * Real.log 4 + c) + Real.log (2 * C) := by
      have hU4 : (U : ℝ) * Real.log 4 ≤ C * M * Real.log 4 := by nlinarith
      have hCM : 0 ≤ C * (M : ℝ) * Real.log 4 := by positivity
      linarith [hQup, hlogU1, hU4, hCM]
    linarith
  have hlog2C : 0 ≤ Real.log (2 * C) := Real.log_nonneg (by linarith)
  have hlog2C_le : Real.log (2 * C) ≤ (M : ℝ) * Real.log (2 * C) := by
    nlinarith [show (1 : ℝ) ≤ M by exact_mod_cast (by omega : 1 ≤ M)]
  have hK_ineq : (M : ℝ) * K < (M : ℝ) * Real.log (M : ℝ) :=
    mul_lt_mul_of_pos_left hlogM_gt hMpos
  have : (M : ℝ) * (Real.log (M : ℝ) - Real.log (2 * C) - 50) ≤
      (M : ℝ) * (2 + 2 * C * Real.log 4 + c + Real.log (2 * C)) := by linarith [hcontra, hlog2C_le]
  have hsub_le : Real.log (M : ℝ) - Real.log (2 * C) - 50 ≤
      2 + 2 * C * Real.log 4 + c + Real.log (2 * C) := le_of_mul_le_mul_left this hMpos
  simp only [K] at hlogM_gt
  linarith [hlogM_gt, hsub_le]

end MellinBarriers
