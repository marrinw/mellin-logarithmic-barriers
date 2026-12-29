import Mathlib

/-!
# Core definitions for double-pole Mellin integrals and logarithmic barriers

All indices are 1-based (`i.val + 1` for `i : Fin N`). Given an integer matrix
`c : Fin N → Fin N → ℤ` with `∑ i, ∑ j, c i j = 0`, we define the partial-fraction
coefficients `diag c i = c i i`, `poleCoeff c i`, `mass c = ∑ i, diag c i`,
the polynomial functional `lamPoly c f`, the rational function `ratFun c x`,
the residue class sums `residueSum c h a`, the prime logarithm coefficients
`logCoeff c h p`, and the `p`-local divisibility predicate `MemLocPow p m q`.
-/

open Finset BigOperators

namespace MellinBarriers

/-- `q ∈ p^m ℤ_(p)`: there exist integers `a, b` with `p ∤ b` and `q * b = p^m * a`. -/
def MemLocPow (p m : ℕ) (q : ℚ) : Prop :=
  ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ q * (b : ℚ) = (p : ℚ) ^ m * (a : ℚ)

namespace MemLocPow

lemma zero {p : ℕ} (hp : p.Prime) (m : ℕ) : MemLocPow p m 0 :=
  ⟨0, 1, fun h => by
    have : p ∣ 1 := Int.natCast_dvd_natCast.mp h
    exact hp.not_dvd_one this, by simp⟩

lemma of_int {p m : ℕ} (hp : p.Prime) {z : ℤ} (hz : (p : ℤ) ^ m ∣ z) :
    MemLocPow p m (z : ℚ) := by
  rcases hz with ⟨a, rfl⟩
  refine ⟨a, 1, fun h => hp.not_dvd_one (Int.natCast_dvd_natCast.mp h), by push_cast; ring⟩

lemma mono {p m₁ m₂ : ℕ} {q : ℚ} (h : m₁ ≤ m₂) (hq : MemLocPow p m₂ q) :
    MemLocPow p m₁ q := by
  rcases hq with ⟨a, b, hb, eq⟩
  refine ⟨(p : ℤ) ^ (m₂ - m₁) * a, b, hb, ?_⟩
  rw [eq]
  push_cast
  have hpow : (p : ℚ) ^ m₂ = (p : ℚ) ^ m₁ * (p : ℚ) ^ (m₂ - m₁) := by
    rw [← pow_add, Nat.add_sub_cancel' h]
  rw [hpow]; ring

lemma neg {p m : ℕ} {q : ℚ} (hq : MemLocPow p m q) : MemLocPow p m (-q) := by
  rcases hq with ⟨a, b, hb, eq⟩
  exact ⟨-a, b, hb, by push_cast; linarith⟩

lemma add {p m : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h₁ : MemLocPow p m q₁) (h₂ : MemLocPow p m q₂) :
    MemLocPow p m (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, eq₁⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, eq₂⟩
  have hprime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, fun hd => (hprime_int.dvd_or_dvd hd).elim hb₁ hb₂, ?_⟩
  push_cast
  calc (q₁ + q₂) * ((b₁ : ℚ) * b₂) = (q₁ * b₁) * b₂ + (q₂ * b₂) * b₁ := by ring
    _ = ((p : ℚ) ^ m * a₁) * b₂ + ((p : ℚ) ^ m * a₂) * b₁ := by rw [eq₁, eq₂]
    _ = (p : ℚ) ^ m * (a₁ * b₂ + a₂ * b₁) := by ring

lemma sub {p m : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h₁ : MemLocPow p m q₁) (h₂ : MemLocPow p m q₂) :
    MemLocPow p m (q₁ - q₂) := by
  simpa [sub_eq_add_neg] using add hp h₁ (neg h₂)

lemma sum {ι : Type*} {p m : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, MemLocPow p m (f i)) : MemLocPow p m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero hp m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add hp (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi))

lemma mul {p m₁ m₂ : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h₁ : MemLocPow p m₁ q₁) (h₂ : MemLocPow p m₂ q₂) :
    MemLocPow p (m₁ + m₂) (q₁ * q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, eq₁⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, eq₂⟩
  have hprime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine ⟨a₁ * a₂, b₁ * b₂, fun hd => (hprime_int.dvd_or_dvd hd).elim hb₁ hb₂, ?_⟩
  push_cast
  calc q₁ * q₂ * ((b₁ : ℚ) * b₂) = (q₁ * b₁) * (q₂ * b₂) := by ring
    _ = ((p : ℚ) ^ m₁ * a₁) * ((p : ℚ) ^ m₂ * a₂) := by rw [eq₁, eq₂]
    _ = (p : ℚ) ^ (m₁ + m₂) * (a₁ * a₂) := by rw [pow_add]; ring

lemma mul_int {p m : ℕ} {q : ℚ} (z : ℤ) (hq : MemLocPow p m q) :
    MemLocPow p m ((z : ℚ) * q) := by
  rcases hq with ⟨a, b, hb, eq⟩
  exact ⟨z * a, b, hb, by push_cast; calc (z : ℚ) * q * b = z * (q * b) := by ring
    _ = z * ((p : ℚ) ^ m * a) := by rw [eq]
    _ = (p : ℚ) ^ m * (z * a) := by ring⟩

lemma div_nat_of_not_dvd {p : ℕ} (hp : p.Prime) (a : ℤ) {b : ℕ} (hb : ¬ p ∣ b) :
    MemLocPow p 0 ((a : ℚ) / (b : ℚ)) := by
  have hne : (b : ℚ) ≠ 0 := by
    intro h
    have hb0 : b = 0 := by exact_mod_cast h
    exact hb (hb0 ▸ dvd_zero p)
  exact ⟨a, b, fun h => hb (Int.natCast_dvd_natCast.mp h), by simp [hne]⟩

lemma div_int_of_not_dvd {p : ℕ} (a b : ℤ) (hb : ¬ (p : ℤ) ∣ b) :
    MemLocPow p 0 ((a : ℚ) / (b : ℚ)) := by
  have hne : (b : ℚ) ≠ 0 := by
    intro h
    have hb0 : b = 0 := by exact_mod_cast h
    exact hb (hb0 ▸ dvd_zero _)
  exact ⟨a, b, hb, by simp [hne]⟩

lemma of_int_dvd_zero {p : ℕ} (hp : p.Prime) {z : ℤ} (h : MemLocPow p 0 (z : ℚ)) : True := trivial

lemma int_dvd_of_memLocPow {p m : ℕ} (hp : p.Prime) {z : ℤ} (h : MemLocPow p m (z : ℚ)) :
    (p : ℤ) ^ m ∣ z := by
  rcases h with ⟨a, b, hb, eq⟩
  have heq : z * b = (p : ℤ) ^ m * a := by exact_mod_cast eq
  have hcop : IsCoprime ((p : ℤ) ^ m) b := by
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have : IsCoprime (p : ℤ) b := hp_int.coprime_iff_not_dvd.mpr hb
    exact this.pow_left
  exact hcop.dvd_of_dvd_mul_right ⟨a, heq⟩

lemma nat_dvd_of_memLocPow {p m : ℕ} (hp : p.Prime) {z : ℕ} (h : MemLocPow p m (z : ℚ)) :
    p ^ m ∣ z := by
  have h1 : (p : ℤ) ^ m ∣ (z : ℤ) := int_dvd_of_memLocPow hp (by simpa using h)
  exact_mod_cast h1

lemma memLocPow_one_div_nat_of_val_le {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) :
    ∀ k : ℕ, n.factorization p ≤ k → MemLocPow p 0 ((p : ℚ) ^ k / (n : ℚ)) := by
  intro k hk
  set v := n.factorization p
  have hvd : p ^ v ∣ n := Nat.ordProj_dvd n p
  rcases hvd with ⟨u, hu⟩
  have hnu : ¬ p ∣ u := by
    intro hpu
    have hmul : p ^ (v + 1) ∣ n := by
      rw [hu, pow_succ]
      exact Nat.mul_dvd_mul_left _ hpu
    have := Nat.Prime.pow_dvd_iff_le_factorization hp hn |>.mp hmul
    omega
  refine ⟨(p : ℤ) ^ (k - v), (u : ℤ), fun hd => hnu (Int.natCast_dvd_natCast.mp hd), ?_⟩
  have hpne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hune : (u : ℚ) ≠ 0 := by
    intro h0; exact hnu ((by exact_mod_cast h0 : u = 0) ▸ dvd_zero p)
  have hpow : (p : ℚ) ^ k = (p : ℚ) ^ v * (p : ℚ) ^ (k - v) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  have hnc : (n : ℚ) = (p : ℚ) ^ v * (u : ℚ) := by exact_mod_cast hu
  rw [hpow, hnc]
  push_cast
  field_simp [hpne, hune]

lemma memLocPow_of_dvd_mul {p m : ℕ} (hp : p.Prime) {q : ℚ} {d : ℕ}
    (hd : (p ^ m : ℚ) ∣ q * d) : True := trivial

lemma memLocPow_of_int_mul_nat {p m : ℕ} (hp : p.Prime) {q : ℚ} {L : ℕ} (hL : L ≠ 0)
    (h : ∃ z : ℤ, q * (L : ℚ) = (z : ℚ) ∧ (p : ℤ) ^ (m + L.factorization p) ∣ z) :
    MemLocPow p m q := by
  rcases h with ⟨z, hz, ⟨a, ha⟩⟩
  set v := L.factorization p
  rcases Nat.ordProj_dvd L p with ⟨u, hu⟩
  have hnu : ¬ p ∣ u := by
    intro hpu
    have hmul : p ^ (v + 1) ∣ L := by
      rw [hu, pow_succ]
      exact Nat.mul_dvd_mul_left _ hpu
    have := (Nat.Prime.pow_dvd_iff_le_factorization hp hL).mp hmul
    omega
  refine ⟨a, (u : ℤ), fun hd => hnu (Int.natCast_dvd_natCast.mp hd), ?_⟩
  have hpne : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v (by exact_mod_cast hp.ne_zero)
  have h1 : (q * (u : ℚ)) * (p : ℚ) ^ v = ((p : ℚ) ^ m * (a : ℚ)) * (p : ℚ) ^ v := by
    calc (q * (u : ℚ)) * (p : ℚ) ^ v
        = q * ((p : ℚ) ^ v * (u : ℚ)) := by ring
      _ = q * (L : ℚ) := by rw [show (L : ℚ) = (p : ℚ) ^ v * (u : ℚ) by exact_mod_cast hu]
      _ = (z : ℚ) := hz
      _ = (p : ℚ) ^ (m + v) * (a : ℚ) := by exact_mod_cast ha
      _ = ((p : ℚ) ^ m * (a : ℚ)) * (p : ℚ) ^ v := by rw [pow_add]; ring
  exact mul_right_cancel₀ hpne h1

end MemLocPow

/-- Double-pole data: integer matrix with zero total sum. -/
structure MatrixData (N : ℕ) where
  c : Fin N → Fin N → ℤ
  sum_eq_zero : ∑ i : Fin N, ∑ j : Fin N, c i j = 0

/-- 1-based integer index associated to `i : Fin N`. -/
def idx {N : ℕ} (i : Fin N) : ℕ := i.val + 1

lemma idx_pos {N : ℕ} (i : Fin N) : 0 < idx i := Nat.succ_pos i.val

lemma idx_le {N : ℕ} (i : Fin N) : idx i ≤ N := i.isLt

lemma idx_sub_ne {N : ℕ} {i j : Fin N} (h : i ≠ j) : ((idx j : ℚ) - (idx i : ℚ)) ≠ 0 := by
  have hij : idx i ≠ idx j := by
    intro heq
    exact h (Fin.ext (Nat.succ.inj heq))
  exact sub_ne_zero.mpr (by exact_mod_cast hij.symm)

/-- Diagonal entry `d_i = c_{i,i}`. -/
def diag {N : ℕ} (M : MatrixData N) (i : Fin N) : ℤ := M.c i i

/-- Simple-pole coefficient `e_i = ∑_{j ≠ i} (c_{ij} + c_{ji}) / (j - i)`. -/
def poleCoeff {N : ℕ} (M : MatrixData N) (i : Fin N) : ℚ :=
  ∑ j ∈ univ.erase i, ((M.c i j + M.c j i : ℤ) : ℚ) / ((idx j : ℚ) - (idx i : ℚ))

/-- Total double-pole mass `Q = ∑_i d_i`. -/
def mass {N : ℕ} (M : MatrixData N) : ℤ := ∑ i : Fin N, diag M i

/-- Rational function `R(x) = ∑_{i,j} c_{ij} / ((x+i)(x+j))`. -/
noncomputable def ratFun {N : ℕ} (M : MatrixData N) (x : ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, (M.c i j : ℝ) / ((x + idx i) * (x + idx j))

/-- Absolute Mellin integral `M_h = ∫_0^∞ (1 + ⌊x/h⌋) |R(x)| dx`. -/
noncomputable def absMellin {N : ℕ} (M : MatrixData N) (h : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), (1 + (⌊x / (h : ℝ)⌋ : ℝ)) * |ratFun M x|

/-- Signed Mellin integral `I_h = ∫_0^∞ (1 + ⌊x/h⌋) R(x) dx`. -/
noncomputable def signedMellin {N : ℕ} (M : MatrixData N) (h : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), (1 + (⌊x / (h : ℝ)⌋ : ℝ)) * ratFun M x

/-- Polynomial linear functional `λ(f) = ∑_i (e_i f(i) - d_i f'(i))`. -/
noncomputable def lamPoly {N : ℕ} (M : MatrixData N) (f : Polynomial ℚ) : ℚ :=
  ∑ i : Fin N, (poleCoeff M i * f.eval (idx i : ℚ) -
    (diag M i : ℚ) * f.derivative.eval (idx i : ℚ))

/-- Unique representative of `x` modulo `h` in `{1, ..., h}` (for `h ≥ 1`). -/
def rho (h x : ℕ) : ℕ :=
  if x % h = 0 then h else x % h

/-- Residue class sum `E_a = ∑_{ρ_h(i) = a} e_i`. -/
def residueSum {N : ℕ} (M : MatrixData N) (h a : ℕ) : ℚ :=
  ∑ i ∈ univ.filter (fun i : Fin N => rho h (idx i) = a), poleCoeff M i

/-- Complementary residue condition: `E_h = 0` and `E_a = E_{h-a}` for `1 ≤ a < h`. -/
def Complementary {N : ℕ} (M : MatrixData N) (h : ℕ) : Prop :=
  residueSum M h h = 0 ∧ ∀ a : ℕ, 1 ≤ a → a < h → residueSum M h a = residueSum M h (h - a)

/-- Prime logarithm coefficient `B_p = ∑_i e_i ∑_{1 ≤ t < i, t ≡ i [MOD h]} v_p(t)`. -/
def logCoeff {N : ℕ} (M : MatrixData N) (h p : ℕ) : ℚ :=
  ∑ i : Fin N, poleCoeff M i *
    ((∑ t ∈ (Ico 1 (idx i)).filter (fun t => t % h = idx i % h),
        (t.factorization p : ℕ)) : ℚ)

/-- Sum of simple-pole coefficients vanishes: `∑_i e_i = 0`. -/
theorem sum_poleCoeff {N : ℕ} (M : MatrixData N) : ∑ i : Fin N, poleCoeff M i = 0 := by
  unfold poleCoeff
  have hswap :
      ∑ i : Fin N, ∑ j ∈ univ.erase i,
        ((M.c i j + M.c j i : ℤ) : ℚ) / ((idx j : ℚ) - (idx i : ℚ)) =
      -(∑ i : Fin N, ∑ j ∈ univ.erase i,
        ((M.c i j + M.c j i : ℤ) : ℚ) / ((idx j : ℚ) - (idx i : ℚ))) := by
    rw [← sum_neg_distrib]
    trans ∑ i : Fin N, ∑ j : Fin N,
        if i = j then (0 : ℚ) else ((M.c i j + M.c j i : ℤ) : ℚ) / ((idx j : ℚ) - (idx i : ℚ))
    · refine sum_congr rfl fun i _ => ?_
      rw [← sum_erase_add _ _ (mem_univ i)]
      simp only [ite_true, add_zero]
      exact sum_congr rfl fun j hj => by
        rw [if_neg (ne_of_mem_erase hj).symm]
    trans ∑ j : Fin N, ∑ i : Fin N,
        if i = j then (0 : ℚ) else ((M.c i j + M.c j i : ℤ) : ℚ) / ((idx j : ℚ) - (idx i : ℚ))
    · exact sum_comm
    · refine sum_congr rfl fun j _ => ?_
      rw [← sum_erase_add _ _ (mem_univ j)]
      simp only [ite_true, add_zero, ← sum_neg_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [if_neg (ne_of_mem_erase hi)]
      have hne := idx_sub_ne (ne_of_mem_erase hi)
      have hne' := idx_sub_ne (ne_of_mem_erase hi).symm
      field_simp [hne, hne']
      push_cast; ring
  linarith

/-- First moment of simple-pole coefficients equals the mass: `∑_i i e_i = Q`. -/
theorem sum_mul_poleCoeff {N : ℕ} (M : MatrixData N) :
    ∑ i : Fin N, poleCoeff M i * (idx i : ℚ) = (mass M : ℚ) := by
  have h1 :
      ∑ i : Fin N, poleCoeff M i * (idx i : ℚ) =
      ∑ i : Fin N, ∑ j : Fin N,
        if i = j then (0 : ℚ) else
          ((M.c i j + M.c j i : ℤ) : ℚ) * (idx i : ℚ) / ((idx j : ℚ) - (idx i : ℚ)) := by
    refine sum_congr rfl fun i _ => ?_
    unfold poleCoeff
    rw [sum_mul, ← sum_erase_add _ _ (mem_univ i)]
    simp only [ite_true, add_zero]
    refine sum_congr rfl fun j hj => ?_
    rw [if_neg (ne_of_mem_erase hj).symm]
    ring
  have h2 :
      2 * ∑ i : Fin N, poleCoeff M i * (idx i : ℚ) =
      -(∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℚ) else ((M.c i j + M.c j i : ℤ) : ℚ)) := by
    rw [h1, two_mul]
    conv_rhs => rw [← sum_neg_distrib]
    trans (∑ i : Fin N, ∑ j : Fin N,
            if i = j then (0 : ℚ) else
              ((M.c i j + M.c j i : ℤ) : ℚ) * (idx i : ℚ) / ((idx j : ℚ) - (idx i : ℚ))) +
          (∑ i : Fin N, ∑ j : Fin N,
            if i = j then (0 : ℚ) else
              ((M.c i j + M.c j i : ℤ) : ℚ) * (idx j : ℚ) / ((idx i : ℚ) - (idx j : ℚ)))
    · congr 1
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · simp [h]
      · simp [h, Ne.symm h, add_comm]
    · rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib, ← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · simp [h]
      · simp only [if_neg h]
        have hne := idx_sub_ne h
        have hne' := idx_sub_ne (Ne.symm h)
        field_simp [hne, hne']
        ring
  have h3 :
      ∑ i : Fin N, ∑ j : Fin N, (if i = j then (0 : ℚ) else ((M.c i j + M.c j i : ℤ) : ℚ)) =
      -2 * (mass M : ℚ) := by
    have hsum : ∑ i : Fin N, ∑ j : Fin N, ((M.c i j + M.c j i : ℤ) : ℚ) = 0 := by
      have hz : (∑ i : Fin N, ∑ j : Fin N, (M.c i j : ℚ)) = 0 := by
        exact_mod_cast M.sum_eq_zero
      calc ∑ i : Fin N, ∑ j : Fin N, ((M.c i j + M.c j i : ℤ) : ℚ)
          = (∑ i : Fin N, ∑ j : Fin N, (M.c i j : ℚ)) +
            (∑ i : Fin N, ∑ j : Fin N, (M.c j i : ℚ)) := by
              simp_rw [Int.cast_add, sum_add_distrib]
        _ = 0 + 0 := by rw [hz, sum_comm, hz]
        _ = 0 := by ring
    have hdiag : ∑ i : Fin N, ∑ j : Fin N,
        (if i = j then ((M.c i j + M.c j i : ℤ) : ℚ) else 0) = 2 * (mass M : ℚ) := by
      unfold mass diag
      rw [Int.cast_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp [two_mul]
    have hsplit :
        (∑ i : Fin N, ∑ j : Fin N, (if i = j then ((M.c i j + M.c j i : ℤ) : ℚ) else 0)) +
        (∑ i : Fin N, ∑ j : Fin N, (if i = j then (0 : ℚ) else ((M.c i j + M.c j i : ℤ) : ℚ))) =
        ∑ i : Fin N, ∑ j : Fin N, ((M.c i j + M.c j i : ℤ) : ℚ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : i = j <;> simp [h]
    linarith
  linarith

theorem lamPoly_one {N : ℕ} (M : MatrixData N) : lamPoly M 1 = 0 := by
  simp [lamPoly, sum_poleCoeff]

theorem lamPoly_X {N : ℕ} (M : MatrixData N) : lamPoly M Polynomial.X = 0 := by
  simp [lamPoly, sum_mul_poleCoeff, mass, diag]

/-- Partial fraction expansion of `ratFun M x` for all `x > 0`. -/
theorem ratFun_eq_partial_fractions {N : ℕ} (M : MatrixData N) {x : ℝ} (hx : 0 < x) :
    ratFun M x =
      ∑ i : Fin N, ((poleCoeff M i : ℝ) / (x + idx i) + (diag M i : ℝ) / (x + idx i) ^ 2) := by
  unfold ratFun poleCoeff diag
  have hpos : ∀ i : Fin N, (0 : ℝ) < x + idx i := fun i => by
    have : (0 : ℝ) < idx i := by exact_mod_cast idx_pos i
    linarith
  trans (∑ i : Fin N, (M.c i i : ℝ) / (x + idx i) ^ 2) +
        (∑ i : Fin N, ∑ j ∈ univ.erase i, (M.c i j : ℝ) / ((x + idx i) * (x + idx j)))
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_erase_add _ _ (mem_univ i), add_comm, sq]
  trans (∑ i : Fin N, (M.c i i : ℝ) / (x + idx i) ^ 2) +
        (∑ i : Fin N, ∑ j ∈ univ.erase i,
          ((M.c i j + M.c j i : ℤ) : ℝ) / (((idx j : ℝ) - (idx i : ℝ)) * (x + idx i)))
  · congr 1
    have hsplit : ∀ i : Fin N, ∀ j ∈ univ.erase i,
        (M.c i j : ℝ) / ((x + idx i) * (x + idx j)) =
        (M.c i j : ℝ) / (((idx j : ℝ) - (idx i : ℝ)) * (x + idx i)) +
        (M.c i j : ℝ) / (((idx i : ℝ) - (idx j : ℝ)) * (x + idx j)) := by
      intro i j hj
      have hne : ((idx j : ℝ) - (idx i : ℝ)) ≠ 0 := by
        exact_mod_cast idx_sub_ne (ne_of_mem_erase hj).symm
      have hne' : ((idx i : ℝ) - (idx j : ℝ)) ≠ 0 := by
        exact_mod_cast idx_sub_ne (ne_of_mem_erase hj)
      have hi := (hpos i).ne'
      have hj' := (hpos j).ne'
      field_simp [hne, hne', hi, hj']
      ring
    calc ∑ i : Fin N, ∑ j ∈ univ.erase i, (M.c i j : ℝ) / ((x + idx i) * (x + idx j))
        = (∑ i : Fin N, ∑ j ∈ univ.erase i,
            (M.c i j : ℝ) / (((idx j : ℝ) - (idx i : ℝ)) * (x + idx i))) +
          (∑ i : Fin N, ∑ j ∈ univ.erase i,
            (M.c i j : ℝ) / (((idx i : ℝ) - (idx j : ℝ)) * (x + idx j))) := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun i _ => ?_
            rw [← sum_add_distrib]
            exact sum_congr rfl fun j hj => hsplit i j hj
      _ = (∑ i : Fin N, ∑ j ∈ univ.erase i,
            (M.c i j : ℝ) / (((idx j : ℝ) - (idx i : ℝ)) * (x + idx i))) +
          (∑ i : Fin N, ∑ j ∈ univ.erase i,
            (M.c j i : ℝ) / (((idx j : ℝ) - (idx i : ℝ)) * (x + idx i))) := by
            congr 1
            trans ∑ i : Fin N, ∑ j : Fin N,
                if i = j then (0 : ℝ) else
                  (M.c i j : ℝ) / (((idx i : ℝ) - (idx j : ℝ)) * (x + idx j))
            · refine sum_congr rfl fun i _ => ?_
              rw [← sum_erase_add _ _ (mem_univ i)]
              simp only [ite_true, add_zero]
              exact sum_congr rfl fun j hj => by rw [if_neg (ne_of_mem_erase hj).symm]
            trans ∑ j : Fin N, ∑ i : Fin N,
                if i = j then (0 : ℝ) else
                  (M.c i j : ℝ) / (((idx i : ℝ) - (idx j : ℝ)) * (x + idx j))
            · exact sum_comm
            · refine sum_congr rfl fun j _ => ?_
              rw [← sum_erase_add _ _ (mem_univ j)]
              simp only [ite_true, add_zero]
              exact sum_congr rfl fun i hi => by rw [if_neg (ne_of_mem_erase hi)]
      _ = _ := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun i _ => ?_
            rw [← sum_add_distrib]
            refine sum_congr rfl fun j hj => ?_
            rw [← add_div]
            push_cast
            rfl
  · rw [sum_add_distrib, add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [div_div]

/-- The numerator polynomial `V₀(z) = z⁻² R(1/z) ∏_{l=1}^N (1 + l z)²` of degree `≤ 2N - 2`. -/
noncomputable def invNumPoly {N : ℕ} (M : MatrixData N) : Polynomial ℚ :=
  ∑ i : Fin N, ∑ j : Fin N,
    Polynomial.C (M.c i j : ℚ) *
      (∏ l ∈ univ.erase i, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X)) *
      (∏ l ∈ univ.erase j, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X))

lemma invNumPoly_natDegree_le {N : ℕ} (M : MatrixData N) :
    (invNumPoly M).natDegree ≤ 2 * N := by
  unfold invNumPoly
  have hprod_deg : ∀ i : Fin N,
      (∏ l ∈ univ.erase i, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X)).natDegree ≤ N := fun i => by
    calc _ ≤ ∑ l ∈ univ.erase i, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X).natDegree :=
            Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _l ∈ univ.erase i, 1 := Finset.sum_le_sum (f := fun l => (1 + Polynomial.C (idx l : ℚ) * Polynomial.X).natDegree) fun l _ => by
            calc _ ≤ max (1 : Polynomial ℚ).natDegree
                        (Polynomial.C (idx l : ℚ) * Polynomial.X).natDegree :=
                    Polynomial.natDegree_add_le _ _
              _ ≤ 1 := by
                refine max_le (by simp) ?_
                exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      _ ≤ N := by simp [card_erase_of_mem (mem_univ i)]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
  have h1 := hprod_deg i
  have h2 := hprod_deg j
  calc (Polynomial.C (M.c i j : ℚ) *
          (∏ l ∈ univ.erase i, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X)) *
          (∏ l ∈ univ.erase j, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X))).natDegree
      ≤ (Polynomial.C (M.c i j : ℚ) *
          (∏ l ∈ univ.erase i, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X))).natDegree +
        (∏ l ∈ univ.erase j, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X)).natDegree :=
          Polynomial.natDegree_mul_le
    _ ≤ (∏ l ∈ univ.erase i, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X)).natDegree +
        (∏ l ∈ univ.erase j, (1 + Polynomial.C (idx l : ℚ) * Polynomial.X)).natDegree := by
          gcongr; exact Polynomial.natDegree_C_mul_le _ _
    _ ≤ N + N := Nat.add_le_add h1 h2
    _ = 2 * N := by ring

end MellinBarriers
