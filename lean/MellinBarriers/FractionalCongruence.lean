import Mathlib
import MellinBarriers.Defs
import MellinBarriers.FiniteDiff

/-!
# Fractional-grid prime congruence (Lemma 5.1 & Lemma 4.1)

Formalizes Lemma 1 of `rational_grid_logs.md` (which specializes at `h = 1`
to Lemma 3 of `mellin_barrier.md`):

For `1 ≤ h ≤ N`, prime `p > √N` with `p ∤ h`, under the complementary residue
condition `E_h = 0`, `E_a = E_{h-a}` (`1 ≤ a < h`), if `λ(X^r) = 0` for `r < k`
and `k ≥ 2`, then
`Q - h * p * B_p ∈ p ^ (k / p - 1) ℤ_(p)`.
-/

open Finset BigOperators

namespace MellinBarriers

/-- Residue class cancellation under `Complementary M h` and `p ∤ h`:
`∑_i e_i * ρ_h(i * p⁻¹) = 0`. -/
lemma complementary_residue_cancel {N h p : ℕ} (M : MatrixData N)
    (hh : 1 ≤ h) (hp : p.Prime) (hp_ndvd : ¬ p ∣ h) (hcomp : Complementary M h) :
    ∑ i : Fin N, poleCoeff M i * ((rho h (idx i * (Nat.gcdA p h % h + h).toNat) : ℕ) : ℚ) = 0 := by
  -- Use `pinv : ℕ` with `(p * pinv) % h = 1 % h`
  set pinv : ℕ := (Nat.gcdA p h % h + h).toNat
  have hrho_pair : ∀ a : ℕ, 1 ≤ a → a < h →
      rho h (a * pinv) + rho h ((h - a) * pinv) = h := by
    intro a ha1 hah
    have hcop : Nat.Coprime p h := hp.coprime_iff_not_dvd.mpr hp_ndvd
    have hpinv : ((p * pinv : ℕ) : ZMod h) = 1 := by
      have hg : (p : ℤ) * Nat.gcdA p h + (h : ℤ) * Nat.gcdB p h = 1 := by
        have := Nat.gcd_eq_gcd_ab p h
        rw [hcop.gcd_eq_one] at this; exact this.symm
      have hnonneg : 0 ≤ Nat.gcdA p h % h + h := by
        have := Int.emod_nonneg (Nat.gcdA p h) (by omega : (h : ℤ) ≠ 0); omega
      have hcast : (pinv : ℤ) = Nat.gcdA p h % h + h := Int.toNat_of_nonneg hnonneg
      have hmod : ((p : ℤ) * (pinv : ℤ)) % h = 1 % h := by
        rw [hcast]
        have : (p : ℤ) * (Nat.gcdA p h % h + h) ≡ (p : ℤ) * Nat.gcdA p h [ZMOD h] := by
          rw [Int.ModEq]; simp [Int.mul_emod, Int.add_emod]
        have h2 : (p : ℤ) * Nat.gcdA p h ≡ 1 [ZMOD h] := by
          rw [Int.modEq_iff_dvd]; exact ⟨Nat.gcdB p h, by linarith⟩
        exact this.trans h2
      have hmod_nat : (p * pinv) % h = 1 % h := by exact_mod_cast hmod
      simpa using congrArg (Nat.cast : ℕ → ZMod h) hmod_nat
    have hne : a * pinv % h ≠ 0 := by
      intro hz
      have h1 : ((a : ZMod h) * (pinv : ZMod h)) = 0 := by
        have : ((a * pinv : ℕ) : ZMod h) = 0 :=
          (ZMod.natCast_eq_zero_iff (a * pinv) h).mpr (Nat.dvd_of_mod_eq_zero hz)
        simpa [Nat.cast_mul] using this
      have h2 : (a : ZMod h) = 0 := by
        calc (a : ZMod h) = (a : ZMod h) * 1 := (mul_one _).symm
          _ = (a : ZMod h) * ((p : ZMod h) * (pinv : ZMod h)) := by rw [← hpinv]; push_cast; rfl
          _ = ((a : ZMod h) * (pinv : ZMod h)) * (p : ZMod h) := by ring
          _ = 0 := by rw [h1, zero_mul]
      have hdvd : h ∣ a := (ZMod.natCast_eq_zero_iff a h).mp h2
      have := Nat.le_of_dvd (by omega) hdvd; omega
    have hsum_mod : (a * pinv % h + (h - a) * pinv % h) % h = 0 := by
      rw [← Nat.add_mod, ← add_mul, Nat.add_sub_cancel' hah.le, Nat.mul_mod_right]
    have hlt1 : a * pinv % h < h := Nat.mod_lt _ hh
    have hlt2 : (h - a) * pinv % h < h := Nat.mod_lt _ hh
    have hne2 : (h - a) * pinv % h ≠ 0 := by
      intro hz; rw [hz, add_zero, Nat.mod_eq_of_lt hlt1] at hsum_mod; exact hne hsum_mod
    unfold rho
    rw [if_neg hne, if_neg hne2]
    have : a * pinv % h + (h - a) * pinv % h = h := by
      have hlt_sum : a * pinv % h + (h - a) * pinv % h < 2 * h := by omega
      have hpos_sum : 0 < a * pinv % h + (h - a) * pinv % h := by omega
      have hd : h ∣ a * pinv % h + (h - a) * pinv % h := Nat.dvd_of_mod_eq_zero hsum_mod
      rcases hd with ⟨k, hk⟩
      have hk1 : k = 1 := by nlinarith
      rw [hk, hk1, mul_one]
    exact this
  -- Group `∑ i : Fin N` by `a = rho h (idx i)`
  have hgroup :
      ∑ i : Fin N, poleCoeff M i * (rho h (idx i * pinv) : ℚ) =
      ∑ a ∈ Icc 1 h, residueSum M h a * (rho h (a * pinv) : ℚ) := by
    unfold residueSum
    simp_rw [Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have ha_mem : rho h (idx i) ∈ Icc 1 h := by
      unfold rho
      by_cases hz : idx i % h = 0
      · simp [hz, hh]
      · simp only [if_neg hz, mem_Icc]
        exact ⟨Nat.pos_of_ne_zero hz, (Nat.mod_lt _ hh).le⟩
    rw [Finset.sum_eq_single (rho h (idx i))]
    · simp only [ite_true]
      congr 2
      unfold rho
      by_cases hz : idx i % h = 0
      · rw [if_pos hz, show (h * pinv) % h = 0 by rw [Nat.mul_mod_right]]
        have : (idx i * pinv) % h = 0 := by rw [Nat.mul_mod, hz, zero_mul, Nat.zero_mod]
        simp [this]
      · rw [if_neg hz]
        have hm : (idx i % h * pinv) % h = (idx i * pinv) % h := by
          rw [Nat.mul_mod (idx i % h) pinv h, Nat.mod_mod, ← Nat.mul_mod]
        simp only [hm]
    · intro a _ hne; exact if_neg (Ne.symm hne)
    · intro hnot; exact absurd ha_mem hnot
  rw [hgroup]
  have hsplit : ∑ a ∈ Icc 1 h, residueSum M h a * (rho h (a * pinv) : ℚ) =
      residueSum M h h * (rho h (h * pinv) : ℚ) +
      ∑ a ∈ Ico 1 h, residueSum M h a * (rho h (a * pinv) : ℚ) := by
    rw [show Icc 1 h = insert h (Ico 1 h) by ext a; simp only [mem_Icc, mem_Ico, mem_insert]; omega]
    rw [sum_insert (by simp)]
  rw [hsplit, hcomp.1, zero_mul, zero_add]
  have hdouble : 2 * ∑ a ∈ Ico 1 h, residueSum M h a * (rho h (a * pinv) : ℚ) =
      (h : ℚ) * ∑ a ∈ Ico 1 h, residueSum M h a := by
    rw [two_mul]
    conv_lhs =>
      arg 2
      rw [show ∑ a ∈ Ico 1 h, residueSum M h a * (rho h (a * pinv) : ℚ) =
          ∑ a ∈ Ico 1 h, residueSum M h (h - a) * (rho h ((h - a) * pinv) : ℚ) by
        refine Finset.sum_bij (fun a _ => h - a) ?_ ?_ ?_ ?_
        · intro a ha; simp only [mem_Ico] at ha ⊢; omega
        · intro a _ b _ hab; have ha' := mem_Ico.mp (by assumption : a ∈ Ico 1 h); omega
        · intro b hb; simp only [mem_Ico] at hb; exact ⟨h - b, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro a ha; rw [Nat.sub_sub_self (mem_Ico.mp ha).2.le]]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have ha1 : 1 ≤ a := (mem_Ico.mp ha).1
    have hah : a < h := (mem_Ico.mp ha).2
    rw [← hcomp.2 a ha1 hah, ← mul_add]
    have hsum := hrho_pair a ha1 hah
    have : (rho h (a * pinv) : ℚ) + (rho h ((h - a) * pinv) : ℚ) = (h : ℚ) := by exact_mod_cast hsum
    rw [this]; ring
  have hsum_zero : ∑ a ∈ Ico 1 h, residueSum M h a = 0 := by
    have hall : ∑ a ∈ Icc 1 h, residueSum M h a = ∑ i : Fin N, poleCoeff M i := by
      unfold residueSum
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i _ => ?_
      have ha_mem : rho h (idx i) ∈ Icc 1 h := by
        unfold rho; by_cases hz : idx i % h = 0
        · simp [hz, hh]
        · simp only [if_neg hz, mem_Icc]
          exact ⟨Nat.pos_of_ne_zero hz, (Nat.mod_lt _ hh).le⟩
      rw [Finset.sum_eq_single (rho h (idx i))]
      · simp
      · intro a _ hne; exact if_neg (Ne.symm hne)
      · intro hnot; exact absurd ha_mem hnot
    have hs : ∑ a ∈ Icc 1 h, residueSum M h a =
        residueSum M h h + ∑ a ∈ Ico 1 h, residueSum M h a := by
      rw [show Icc 1 h = insert h (Ico 1 h) by ext a; simp only [mem_Icc, mem_Ico, mem_insert]; omega]
      rw [sum_insert (by simp)]
    linarith [hall, hs, sum_poleCoeff M, hcomp.1]
  rw [hsum_zero, mul_zero] at hdouble
  linarith

/-- Counting multiples of `p` below `i` in the residue class `i mod h`, when `p^2 > N` and `p ∤ h`. -/
lemma count_prime_multiples_mod_h {p h i pinv : ℕ} (hp : p.Prime) (hh : 1 ≤ h)
    (hi : 1 ≤ i) (hi_lt : i < p ^ 2) (hpinv : (p * pinv) % h = 1 % h) :
    ((∑ t ∈ (Ico 1 i).filter (fun t => t % h = i % h), t.factorization p) : ℤ) * (h * p : ℤ) =
      (i : ℤ) - (rho p i : ℤ) + (p : ℤ) * (rho h (rho p i * pinv) : ℤ) -
        (p : ℤ) * (rho h (i * pinv) : ℤ) := by
  set q := (i - 1) / p
  set r := rho p i
  have hir : i = p * q + r := by
    unfold r rho
    by_cases hz : i % p = 0
    · rw [if_pos hz]
      have h1 : i = p * (i / p) := by
        have := Nat.div_add_mod i p; rw [hz, add_zero] at this; exact this.symm
      have hpos : 1 ≤ i / p :=
        Nat.div_pos (Nat.le_of_dvd hi (Nat.dvd_of_mod_eq_zero hz)) hp.pos
      have hdiv_eq : i / p = q + 1 := by
        have hp1 := hp.pos
        have hsub : i - 1 = p * (i / p - 1) + (p - 1) := by
          have : p * (i / p - 1) + p = p * (i / p) := by
            calc p * (i / p - 1) + p = p * (i / p - 1 + 1) := by ring
              _ = p * (i / p) := by rw [Nat.sub_add_cancel hpos]
          omega
        have hq_eq : q = i / p - 1 := by
          change (i - 1) / p = i / p - 1
          rw [hsub, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega : p - 1 < p), add_zero]
        omega
      rw [h1, hdiv_eq, mul_add, mul_one]
    · rw [if_neg hz]
      have h1 := Nat.div_add_mod i p
      have h2 : i / p = (i - 1) / p := by
        have : i = p * (i / p) + i % p := h1.symm
        have hm1 : 1 ≤ i % p := Nat.pos_of_ne_zero hz
        have hmlt : i % p < p := Nat.mod_lt i hp.pos
        have hsub : i - 1 = p * (i / p) + (i % p - 1) := by omega
        rw [hsub, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega : i % p - 1 < p), add_zero]
      change i = p * ((i - 1) / p) + i % p
      rw [← h2]; exact h1.symm
  have hr1 : 1 ≤ r := by
    unfold r rho; by_cases hz : i % p = 0
    · simp [hz]; exact hp.pos
    · simp [hz]; exact Nat.pos_of_ne_zero hz
  have hrp : r ≤ p := by
    unfold r rho; by_cases hz : i % p = 0
    · simp [hz]
    · simp [hz]; exact (Nat.mod_lt _ hp.pos).le
  set a := rho h (i * pinv)
  set b := rho h (r * pinv)
  have ha1 : 1 ≤ a := by
    unfold a rho; by_cases hz : (i * pinv) % h = 0 <;> simp [hz, hh]
    exact Nat.pos_of_ne_zero hz
  have hah : a ≤ h := by
    unfold a rho; by_cases hz : (i * pinv) % h = 0 <;> simp [hz, hh]
    exact (Nat.mod_lt _ hh).le
  have hb1 : 1 ≤ b := by
    unfold b rho; by_cases hz : (r * pinv) % h = 0 <;> simp [hz, hh]
    exact Nat.pos_of_ne_zero hz
  have hbh : b ≤ h := by
    unfold b rho; by_cases hz : (r * pinv) % h = 0 <;> simp [hz, hh]
    exact (Nat.mod_lt _ hh).le
  -- Check `h ∣ q + b - a`
  have hqba_mod : (q + b : ℤ) ≡ (a : ℤ) [ZMOD h] := by
    have hmul : (q : ZMod h) = ((i : ZMod h) - (r : ZMod h)) * (pinv : ZMod h) := by
      have hi_z : (i : ZMod h) = (p : ZMod h) * (q : ZMod h) + (r : ZMod h) := by
        rw [hir]; push_cast; rfl
      have hp_inv : (p : ZMod h) * (pinv : ZMod h) = 1 := by
        simpa using congrArg (Nat.cast : ℕ → ZMod h) hpinv
      calc (q : ZMod h) = 1 * (q : ZMod h) := (one_mul _).symm
        _ = (p : ZMod h) * (pinv : ZMod h) * (q : ZMod h) := by rw [hp_inv]
        _ = ((p : ZMod h) * (q : ZMod h)) * (pinv : ZMod h) := by ring
        _ = ((i : ZMod h) - (r : ZMod h)) * (pinv : ZMod h) := by rw [hi_z]; ring
    have ha_z : (a : ZMod h) = (i : ZMod h) * (pinv : ZMod h) := by
      unfold a rho; by_cases hz : (i * pinv) % h = 0
      · simp only [if_pos hz, ZMod.natCast_self]
        have h0 : ((i * pinv : ℕ) : ZMod h) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hz)
        rw [show (i : ZMod h) * (pinv : ZMod h) = ((i * pinv : ℕ) : ZMod h) by push_cast; rfl, h0]
      · simp [hz, ZMod.natCast_mod]
    have hb_z : (b : ZMod h) = (r : ZMod h) * (pinv : ZMod h) := by
      unfold b rho; by_cases hz : (r * pinv) % h = 0
      · simp only [if_pos hz, ZMod.natCast_self]
        have h0 : ((r * pinv : ℕ) : ZMod h) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hz)
        rw [show (r : ZMod h) * (pinv : ZMod h) = ((r * pinv : ℕ) : ZMod h) by push_cast; rfl, h0]
      · simp [hz, ZMod.natCast_mod]
    have hz : ((q + b : ℤ) : ZMod h) = ((a : ℤ) : ZMod h) := by
      push_cast; rw [hmul, ha_z, hb_z]; ring
    exact (ZMod.intCast_eq_intCast_iff _ _ h).mp hz
  have hd_qba : (h : ℤ) ∣ (q : ℤ) + (b : ℤ) - (a : ℤ) := Int.modEq_iff_dvd.mp hqba_mod.symm
  have hnonneg : 0 ≤ (q : ℤ) + (b : ℤ) - (a : ℤ) := by
    rcases hd_qba with ⟨t, ht⟩
    have hgt : -(h : ℤ) < (h : ℤ) * t := by linarith [ht]
    have ht0 : 0 ≤ t := by
      by_contra hneg; push Not at hneg
      have : t ≤ -1 := by omega
      nlinarith
    nlinarith
  set L : ℕ := ((q + b) - a) / h
  have hL : (L : ℤ) * (h : ℤ) = (q : ℤ) + (b : ℤ) - (a : ℤ) := by
    rcases hd_qba with ⟨t, ht⟩
    have ht0 : 0 ≤ t := by nlinarith
    have hEq : (q + b - a) = h * t.toNat := by
      have : (q : ℤ) + (b : ℤ) - (a : ℤ) = (h : ℤ) * (t.toNat : ℤ) := by
        rw [Int.toNat_of_nonneg ht0]; exact ht
      omega
    have hL_eq : L = t.toNat := by
      unfold L; rw [hEq, Nat.mul_div_cancel_left _ hh]
    rw [hL_eq, Int.toNat_of_nonneg ht0]; linarith
  -- Evaluate the sum of valuations: equals `L`!
  have hsum_eq_L :
      ∑ t ∈ (Ico 1 i).filter (fun t => t % h = i % h), t.factorization p = L := by
    have hterm : ∀ t ∈ (Ico 1 i).filter (fun t => t % h = i % h),
        t.factorization p = if p ∣ t then 1 else 0 := by
      intro t ht
      have htI := mem_Ico.mp (mem_filter.mp ht).1
      by_cases hpt : p ∣ t
      · rw [if_pos hpt]
        have h1 : 1 ≤ t.factorization p :=
          (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mp (by simpa using hpt)
        have h2 : ¬ p ^ 2 ∣ t := fun h => by have := Nat.le_of_dvd (by omega) h; omega
        have h3 : t.factorization p < 2 := by
          by_contra hg; push_neg at hg
          exact h2 ((Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mpr hg)
        omega
      · rw [if_neg hpt]; exact Nat.factorization_eq_zero_of_not_dvd hpt
    rw [sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id]
    have hcard : (((Ico 1 i).filter (fun t => t % h = i % h)).filter (fun t => p ∣ t)).card = L := by
      rw [← Finset.card_range L]
      refine Finset.card_bij (fun t _ => (t / p - a) / h) ?_ ?_ ?_
      · intro t ht
        rcases mem_filter.mp ht with ⟨ht1, ⟨s, rfl⟩⟩
        rcases mem_filter.mp ht1 with ⟨htI, hmod⟩
        rw [mem_Ico] at htI
        rw [Nat.mul_div_cancel_left s hp.pos]
        have hs1 : 1 ≤ s := by nlinarith
        have hsq : s ≤ q := by
          by_contra hgt; push_neg at hgt
          have : p * (q + 1) ≤ p * s := Nat.mul_le_mul_left p hgt
          nlinarith
        have hsa : (s : ZMod h) = (a : ZMod h) := by
          have hp_inv : (p : ZMod h) * (pinv : ZMod h) = 1 := by
            simpa using congrArg (Nat.cast : ℕ → ZMod h) hpinv
          have hm_z : ((p * s : ℕ) : ZMod h) = (i : ZMod h) := by
            simpa [ZMod.natCast_mod] using congrArg (Nat.cast : ℕ → ZMod h) hmod
          have ha_z : (a : ZMod h) = (i : ZMod h) * (pinv : ZMod h) := by
            unfold a rho; by_cases hz : (i * pinv) % h = 0
            · simp only [if_pos hz, ZMod.natCast_self]
              have h0 : ((i * pinv : ℕ) : ZMod h) = 0 :=
                (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hz)
              rw [show (i : ZMod h) * (pinv : ZMod h) = ((i * pinv : ℕ) : ZMod h) by push_cast; rfl, h0]
            · simp [hz, ZMod.natCast_mod]
          rw [ha_z, ← hm_z]; push_cast
          calc (s : ZMod h) = 1 * (s : ZMod h) := (one_mul _).symm
            _ = (p : ZMod h) * (pinv : ZMod h) * (s : ZMod h) := by rw [hp_inv]
            _ = (p : ZMod h) * (s : ZMod h) * (pinv : ZMod h) := by ring
        have hsdvd : (h : ℤ) ∣ (s : ℤ) - (a : ℤ) := by
          have : ((s : ℤ) : ZMod h) = ((a : ℤ) : ZMod h) := by simpa using hsa
          exact (ZMod.intCast_eq_intCast_iff _ _ h).mp this |>.symm |> Int.modEq_iff_dvd.mp
        have hsa_le : a ≤ s := by
          by_contra hlt; push_neg at hlt
          rcases hsdvd with ⟨k, hk⟩
          have : - (h : ℤ) < (s : ℤ) - (a : ℤ) := by omega
          have : (s : ℤ) - (a : ℤ) < 0 := by omega
          by_cases hk0 : 0 ≤ k <;> nlinarith
        have hdiv_lt : (s - a) / h < L := by
          by_contra hge; push_neg at hge
          have h1 : L * h ≤ s - a := (Nat.le_div_iff_mul_le hh).mp hge
          have h2 : (L : ℤ) * (h : ℤ) ≤ (s : ℤ) - (a : ℤ) := by exact_mod_cast h1
          omega
        exact mem_range.mpr hdiv_lt
      · intro t₁ ht₁ t₂ ht₂ heq
        rcases mem_filter.mp ht₁ with ⟨ht₁', ⟨s₁, rfl⟩⟩
        rcases mem_filter.mp ht₂ with ⟨ht₂', ⟨s₂, rfl⟩⟩
        rw [Nat.mul_div_cancel_left s₁ hp.pos, Nat.mul_div_cancel_left s₂ hp.pos] at heq
        have hmod_eq : ∀ s : ℕ, (p * s) % h = i % h → (s : ZMod h) = (a : ZMod h) := fun s hm => by
          have hp_inv : (p : ZMod h) * (pinv : ZMod h) = 1 := by
            simpa using congrArg (Nat.cast : ℕ → ZMod h) hpinv
          have hm_z : ((p * s : ℕ) : ZMod h) = (i : ZMod h) := by
            simpa [ZMod.natCast_mod] using congrArg (Nat.cast : ℕ → ZMod h) hm
          have ha_z : (a : ZMod h) = (i : ZMod h) * (pinv : ZMod h) := by
            unfold a rho; by_cases hz : (i * pinv) % h = 0
            · simp only [if_pos hz, ZMod.natCast_self]
              have h0 : ((i * pinv : ℕ) : ZMod h) = 0 :=
                (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hz)
              rw [show (i : ZMod h) * (pinv : ZMod h) = ((i * pinv : ℕ) : ZMod h) by push_cast; rfl, h0]
            · simp [hz, ZMod.natCast_mod]
          rw [ha_z, ← hm_z]; push_cast
          calc (s : ZMod h) = 1 * (s : ZMod h) := (one_mul _).symm
            _ = (p : ZMod h) * (pinv : ZMod h) * (s : ZMod h) := by rw [hp_inv]
            _ = (p : ZMod h) * (s : ZMod h) * (pinv : ZMod h) := by ring
        have h1 : (s₁ : ZMod h) = (a : ZMod h) := hmod_eq s₁ (mem_filter.mp ht₁').2
        have h2 : (s₂ : ZMod h) = (a : ZMod h) := hmod_eq s₂ (mem_filter.mp ht₂').2
        have hd₁ : (h : ℤ) ∣ (s₁ : ℤ) - (a : ℤ) :=
          Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ h).mp (by simpa using h1)).symm
        have hd₂ : (h : ℤ) ∣ (s₂ : ℤ) - (a : ℤ) :=
          Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ h).mp (by simpa using h2)).symm
        have hs₁_ge : a ≤ s₁ := by
          have htI := mem_Ico.mp (mem_filter.mp ht₁').1
          have : 1 ≤ s₁ := by nlinarith
          by_contra hlt; push_neg at hlt; rcases hd₁ with ⟨k, hk⟩
          by_cases hk0 : 0 ≤ k <;> nlinarith
        have hs₂_ge : a ≤ s₂ := by
          have htI := mem_Ico.mp (mem_filter.mp ht₂').1
          have : 1 ≤ s₂ := by nlinarith
          by_contra hlt; push_neg at hlt; rcases hd₂ with ⟨k, hk⟩
          by_cases hk0 : 0 ≤ k <;> nlinarith
        have hrem₁ : (s₁ - a) % h = 0 := by
          rcases hd₁ with ⟨k, hk⟩
          have hd_z : (h : ℤ) ∣ ((s₁ - a : ℕ) : ℤ) := ⟨k, by omega⟩
          exact Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp hd_z)
        have hrem₂ : (s₂ - a) % h = 0 := by
          rcases hd₂ with ⟨k, hk⟩
          have hd_z : (h : ℤ) ∣ ((s₂ - a : ℕ) : ℤ) := ⟨k, by omega⟩
          exact Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp hd_z)
        have hd1 := Nat.div_add_mod (s₁ - a) h
        have hd2 := Nat.div_add_mod (s₂ - a) h
        rw [hrem₁, add_zero] at hd1; rw [hrem₂, add_zero] at hd2
        rw [heq] at hd1
        have hsub_eq : s₁ - a = s₂ - a := hd1.symm.trans hd2
        congr 1; omega
      · intro l hl
        have hlL : l < L := mem_range.mp hl
        let s := a + h * l
        have hsq : s ≤ q := by
          have h1 : (h : ℤ) * ((l : ℤ) + 1) ≤ (L : ℤ) * (h : ℤ) := by nlinarith
          have h2 : (a : ℤ) + (h : ℤ) * (l : ℤ) ≤ (q : ℤ) := by linarith [hL, h1, hbh]
          exact_mod_cast h2
        refine ⟨p * s, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩, dvd_mul_right p s⟩, ?_⟩
        · exact Nat.mul_pos hp.pos (by omega)
        · have : p * s ≤ p * q := Nat.mul_le_mul_left p hsq
          omega
        · have hp_inv : (p : ZMod h) * (pinv : ZMod h) = 1 := by
            simpa using congrArg (Nat.cast : ℕ → ZMod h) hpinv
          have ha_z : (a : ZMod h) = (i : ZMod h) * (pinv : ZMod h) := by
            unfold a rho; by_cases hz : (i * pinv) % h = 0
            · simp only [if_pos hz, ZMod.natCast_self]
              have h0 : ((i * pinv : ℕ) : ZMod h) = 0 :=
                (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hz)
              rw [show (i : ZMod h) * (pinv : ZMod h) = ((i * pinv : ℕ) : ZMod h) by push_cast; rfl, h0]
            · simp [hz, ZMod.natCast_mod]
          have hz : ((p * s : ℕ) : ZMod h) = (i : ZMod h) := by
            simp only [s]; push_cast; rw [ha_z]
            calc (p : ZMod h) * ((i : ZMod h) * (pinv : ZMod h) + (h : ZMod h) * (l : ZMod h))
                = (i : ZMod h) * ((p : ZMod h) * (pinv : ZMod h)) := by simp; ring
              _ = (i : ZMod h) := by rw [hp_inv, mul_one]
          have := (ZMod.natCast_eq_natCast_iff _ _ h).mp hz
          exact this
        · rw [Nat.mul_div_cancel_left s hp.pos]
          simp only [s, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hh]
    exact hcard
  rw [← Nat.cast_sum, hsum_eq_L]
  have hL' : (L : ℤ) * (h * p : ℤ) = (p : ℤ) * ((q : ℤ) + (b : ℤ) - (a : ℤ)) := by
    calc (L : ℤ) * (h * p : ℤ) = (p : ℤ) * ((L : ℤ) * (h : ℤ)) := by ring
      _ = (p : ℤ) * ((q : ℤ) + (b : ℤ) - (a : ℤ)) := by rw [hL]
  rw [hL']
  have hir_z : (i : ℤ) = (p : ℤ) * (q : ℤ) + (r : ℤ) := by exact_mod_cast hir
  linarith [hir_z]

/-- **Lemma 5.1** (`rational_grid_logs.md` Lemma 1, specializing to Lemma 3 of `mellin_barrier.md` at `h = 1`):
Under `Complementary M h`, for prime `p > √N` with `p ∤ h`, if `λ(X^r) = 0` for all `r < k`,
then `Q - h * p * B_p ∈ p ^ (k / p - 1) ℤ_(p)`. -/
theorem fractional_grid_congruence {N h p k : ℕ} (M : MatrixData N)
    (hh : 1 ≤ h) (hp : p.Prime) (hpN : N < p ^ 2) (hp_ndvd : ¬ p ∣ h)
    (hcomp : Complementary M h)
    (hmin : ∀ r < k, lamPoly M (Polynomial.X ^ r) = 0) :
    MemLocPow p (k / p - 1) ((mass M : ℚ) - (h : ℚ) * (p : ℚ) * logCoeff M h p) := by
  by_cases hm0 : k / p = 0
  · rw [hm0, Nat.zero_sub]
    -- Just show `Q - h * p * B_p ∈ ℤ_(p)` since `v_p(e_i) ≥ -1`!
    have hQ : MemLocPow p 0 (mass M : ℚ) := MemLocPow.of_int hp (by simp)
    have hBp : MemLocPow p 0 ((h : ℚ) * (p : ℚ) * logCoeff M h p) := by
      unfold logCoeff
      rw [Finset.mul_sum]
      refine MemLocPow.sum hp _ _ fun i _ => ?_
      have he : MemLocPow p 0 ((p : ℚ) * poleCoeff M i) := by
        unfold poleCoeff
        rw [Finset.mul_sum]
        refine MemLocPow.sum hp _ _ fun j hj => ?_
        have hne := ne_of_mem_erase hj
        set d : ℤ := (idx j : ℤ) - (idx i : ℤ)
        have hvd : (p : ℤ) ^ 2 ∣ d → False := fun hd2 => by
          have hpos : 0 < |d| := abs_pos.mpr (by
            intro h0
            have h0q : (idx j : ℚ) - (idx i : ℚ) = 0 := by
              change ((idx j : ℤ) - (idx i : ℤ)) = 0 at h0; exact_mod_cast h0
            exact idx_sub_ne hne.symm h0q)
          have hle : (p : ℤ) ^ 2 ≤ |d| := Int.le_of_dvd hpos (by
            rcases le_or_gt 0 d with h0 | h0
            · rwa [abs_of_nonneg h0]
            · rwa [abs_of_neg h0, dvd_neg])
          have hlt : |d| < (N : ℤ) := by
            have := idx_pos i; have := idx_pos j; have := idx_le i; have := idx_le j
            exact abs_lt.mpr ⟨by omega, by omega⟩
          have hpN' : (N : ℤ) < (p : ℤ) ^ 2 := by exact_mod_cast hpN
          linarith
        have hdnz : d.natAbs ≠ 0 := by
          intro h0
          have h0z : d = 0 := Int.natAbs_eq_zero.mp h0
          have h0q : (idx j : ℚ) - (idx i : ℚ) = 0 := by
            change ((idx j : ℤ) - (idx i : ℤ)) = 0 at h0z; exact_mod_cast h0z
          exact idx_sub_ne hne.symm h0q
        have hv1 : d.natAbs.factorization p ≤ 1 := by
          by_contra hg; push Not at hg
          have hd2 : p ^ 2 ∣ d.natAbs := (Nat.Prime.pow_dvd_iff_le_factorization hp hdnz).mpr hg
          exact hvd (by
            have h1 : (p : ℤ) ^ 2 ∣ (d.natAbs : ℤ) := by exact_mod_cast hd2
            exact Int.dvd_natAbs.mp h1)
        have hmem := MemLocPow.memLocPow_one_div_nat_of_val_le hp hdnz 1 hv1
        rw [pow_one] at hmem
        have hsign : (d : ℚ) = (d.natAbs : ℚ) ∨ (d : ℚ) = -(d.natAbs : ℚ) := by
          rcases le_or_gt 0 d with hpos | hneg
          · left; have h := Int.natAbs_of_nonneg hpos
            have : (d : ℚ) = ((d.natAbs : ℤ) : ℚ) := by exact_mod_cast h.symm
            simpa using this
          · right; exact_mod_cast (by omega : d = -(d.natAbs : ℤ))
        have hd_eq : ((idx j : ℚ) - (idx i : ℚ)) = (d : ℚ) := by
          simp only [d]; push_cast; rfl
        rcases hsign with hs | hs
        · have heq : (p : ℚ) * (((M.c i j + M.c j i : ℤ) : ℚ) / ((idx j : ℚ) - (idx i : ℚ))) =
              ((M.c i j + M.c j i : ℤ) : ℚ) * ((p : ℚ) / (d.natAbs : ℚ)) := by
            rw [hd_eq, hs]; ring
          rw [heq]; exact MemLocPow.mul_int _ hmem
        · have heq : (p : ℚ) * (((M.c i j + M.c j i : ℤ) : ℚ) / ((idx j : ℚ) - (idx i : ℚ))) =
              (-(M.c i j + M.c j i) : ℤ) * ((p : ℚ) / (d.natAbs : ℚ)) := by
            rw [hd_eq, hs]; push_cast; ring
          rw [heq]; exact MemLocPow.mul_int _ hmem
      have hheq : (h : ℚ) * (p : ℚ) * (poleCoeff M i *
          ((∑ t ∈ (Ico 1 (idx i)).filter (fun t => t % h = idx i % h), t.factorization p : ℕ) : ℚ)) =
          ((h : ℤ) * ((∑ t ∈ (Ico 1 (idx i)).filter (fun t => t % h = idx i % h),
            t.factorization p : ℕ) : ℤ) : ℚ) * ((p : ℚ) * poleCoeff M i) := by
        push_cast; ring
      rw [← Nat.cast_sum, hheq]
      have hres := MemLocPow.mul_int ((h : ℤ) * ((∑ t ∈ (Ico 1 (idx i)).filter (fun t => t % h = idx i % h),
        t.factorization p : ℕ) : ℤ)) he
      simpa only [Int.cast_mul, Int.cast_natCast] using hres
    exact MemLocPow.sub hp hQ hBp
  · push_neg at hm0
    have hm1 : 1 ≤ k / p := Nat.pos_of_ne_zero hm0
    have hk1 : 1 ≤ k := by
      have := Nat.mul_div_le k p; have := hp.two_le; nlinarith
    set pinv : ℕ := (Nat.gcdA p h % h + h).toNat
    have hpinv : (p * pinv) % h = 1 % h := by
      have hcop : Nat.Coprime p h := hp.coprime_iff_not_dvd.mpr hp_ndvd
      have hg : (p : ℤ) * Nat.gcdA p h + (h : ℤ) * Nat.gcdB p h = 1 := by
        have := Nat.gcd_eq_gcd_ab p h; rw [hcop.gcd_eq_one] at this; exact this.symm
      have hnonneg : 0 ≤ Nat.gcdA p h % h + h := by
        have := Int.emod_nonneg (Nat.gcdA p h) (by omega : (h : ℤ) ≠ 0); omega
      have hcast : (pinv : ℤ) = Nat.gcdA p h % h + h := Int.toNat_of_nonneg hnonneg
      have hmod : ((p : ℤ) * (pinv : ℤ)) % h = 1 % h := by
        rw [hcast]
        have : (p : ℤ) * (Nat.gcdA p h % h + h) ≡ (p : ℤ) * Nat.gcdA p h [ZMOD h] := by
          rw [Int.ModEq]; simp [Int.mul_emod, Int.add_emod]
        have h2 : (p : ℤ) * Nat.gcdA p h ≡ 1 [ZMOD h] := by
          rw [Int.modEq_iff_dvd]; exact ⟨Nat.gcdB p h, by linarith⟩
        exact this.trans h2
      exact_mod_cast hmod
    -- Define the `p`-periodic integer function `f(i) = r(i) - p * ρ_h(r(i) * pinv)`
    let rZ : ℤ → ℤ := fun x => if x % (p : ℤ) = 0 then (p : ℤ) else x % (p : ℤ)
    let f : ℤ → ℤ := fun x => rZ x - (p : ℤ) * (rho h ((rZ x).toNat * pinv) : ℤ)
    have hf_nat : ∀ i : ℕ, f (i : ℤ) = (rho p i : ℤ) - (p : ℤ) * (rho h (rho p i * pinv) : ℤ) := by
      intro i
      have hr : rZ (i : ℤ) = (rho p i : ℤ) := by
        unfold rZ rho
        have hm : (i : ℤ) % (p : ℤ) = ((i % p : ℕ) : ℤ) := by exact_mod_cast rfl
        rw [hm]
        by_cases hz : i % p = 0
        · simp [hz]
        · have hz' : ((i % p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hz
          simp only [if_neg hz, if_neg hz']
      simp only [f, hr, Int.toNat_natCast]
    have hper : ∀ x : ℤ, f (x + p) = f x := by
      intro x
      have : rZ (x + p) = rZ x := by unfold rZ; simp [Int.add_emod]
      simp [f, this]
    have hmod : ∀ x : ℤ, (p : ℤ) ∣ f x - x := by
      intro x
      have hr : (p : ℤ) ∣ rZ x - x := by
        unfold rZ
        by_cases hz : x % (p : ℤ) = 0
        · rw [if_pos hz]
          exact dvd_sub (dvd_refl _) (Int.dvd_of_emod_eq_zero hz)
        · rw [if_neg hz]
          have := Int.emod_add_mul_ediv x p
          exact ⟨-(x / p), by linarith⟩
      have : f x - x = (rZ x - x) - (p : ℤ) * (rho h ((rZ x).toNat * pinv) : ℤ) := by
        unfold f; ring
      rw [this]; exact dvd_sub hr (dvd_mul_right _ _)
    -- Equation (4): `Q - h * p * B_p = ∑ i, e_i * f(i)`
    have hEq4 : (mass M : ℚ) - (h : ℚ) * (p : ℚ) * logCoeff M h p =
        ∑ i : Fin N, poleCoeff M i * (f (idx i : ℤ) : ℚ) := by
      have hcancel := complementary_residue_cancel M hh hp hp_ndvd hcomp
      rw [← sum_mul_poleCoeff M]
      unfold logCoeff
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      simp_rw [← Nat.cast_sum]
      calc ∑ i : Fin N,
              (poleCoeff M i * (idx i : ℚ) -
                (h : ℚ) * (p : ℚ) * (poleCoeff M i *
                  ((∑ t ∈ (Ico 1 (idx i)).filter (fun t => t % h = idx i % h),
                      t.factorization p : ℕ) : ℚ)))
          = ∑ i : Fin N, poleCoeff M i * (f (idx i : ℤ) : ℚ) +
            (p : ℚ) * ∑ i : Fin N, poleCoeff M i * (rho h (idx i * pinv) : ℚ) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine sum_congr rfl fun i _ => ?_
              have hcnt := count_prime_multiples_mod_h hp hh (idx_pos i)
                (lt_of_le_of_lt (idx_le i) hpN) hpinv
              have hcnt_q :
                  ((∑ t ∈ (Ico 1 (idx i)).filter (fun t => t % h = idx i % h),
                    t.factorization p : ℕ) : ℚ) * ((h : ℚ) * (p : ℚ)) =
                  (idx i : ℚ) - (rho p (idx i) : ℚ) +
                    (p : ℚ) * (rho h (rho p (idx i) * pinv) : ℚ) -
                    (p : ℚ) * (rho h (idx i * pinv) : ℚ) := by
                rw [← Nat.cast_sum] at hcnt
                exact_mod_cast hcnt
              rw [Nat.cast_sum] at hcnt_q
              rw [hf_nat (idx i)]
              push_cast
              linarith [congrArg (poleCoeff M i * ·) hcnt_q]
        _ = ∑ i : Fin N, poleCoeff M i * (f (idx i : ℤ) : ℚ) := by
              rw [hcancel, mul_zero, add_zero]
    -- Subtract `λ(F) = 0` where `F = newtonPoly k f`
    rw [hEq4]
    set F := newtonPoly k f
    have hlamF : lamPoly M F = 0 :=
      lamPoly_eq_zero_of_natDegree_lt M hmin (newtonPoly_natDegree_lt hk1 f)
    have hdiff : ∑ i : Fin N, poleCoeff M i * (f (idx i : ℤ) : ℚ) =
        ∑ i : Fin N, (poleCoeff M i * ((f (idx i : ℤ) : ℚ) - F.eval (idx i : ℚ)) +
          (diag M i : ℚ) * F.derivative.eval (idx i : ℚ)) := by
      have : ∑ i : Fin N, poleCoeff M i * (f (idx i : ℤ) : ℚ) - lamPoly M F =
          ∑ i : Fin N, (poleCoeff M i * ((f (idx i : ℤ) : ℚ) - F.eval (idx i : ℚ)) +
            (diag M i : ℚ) * F.derivative.eval (idx i : ℚ)) := by
        unfold lamPoly; rw [← Finset.sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      rwa [hlamF, sub_zero] at this
    rw [hdiff]
    refine MemLocPow.sum hp _ _ fun i _ => MemLocPow.add hp ?_ ?_
    · -- First term: `e_i * (f(i) - F(i))` with `v_p(e_i) ≥ -1` and `p^(k/p) ∣ f(i) - F(i)`
      rcases newtonPoly_sub_dvd (k := k) hp hper hmod (idx i) with ⟨z, hz, heq⟩
      rcases hz with ⟨a, ha⟩
      rw [heq]
      have hpe : MemLocPow p 0 ((p : ℚ) * poleCoeff M i) := by
        unfold poleCoeff
        rw [Finset.mul_sum]
        refine MemLocPow.sum hp _ _ fun j hj => ?_
        have hne := ne_of_mem_erase hj
        set d : ℤ := (idx j : ℤ) - (idx i : ℤ)
        have hdnz : d.natAbs ≠ 0 := by
          intro h0
          have h0z : d = 0 := Int.natAbs_eq_zero.mp h0
          have h0q : (idx j : ℚ) - (idx i : ℚ) = 0 := by
            change ((idx j : ℤ) - (idx i : ℤ)) = 0 at h0z; exact_mod_cast h0z
          exact idx_sub_ne hne.symm h0q
        have hv1 : d.natAbs.factorization p ≤ 1 := by
          by_contra hg; push Not at hg
          have hd2 : p ^ 2 ∣ d.natAbs := (Nat.Prime.pow_dvd_iff_le_factorization hp hdnz).mpr hg
          have hle : p ^ 2 ≤ d.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hdnz) hd2
          have hlt : d.natAbs < N := by
            have := idx_pos i; have := idx_pos j; have := idx_le i; have := idx_le j; omega
          omega
        have hmem := MemLocPow.memLocPow_one_div_nat_of_val_le hp hdnz 1 hv1
        rw [pow_one] at hmem
        have hsign : (d : ℚ) = (d.natAbs : ℚ) ∨ (d : ℚ) = -(d.natAbs : ℚ) := by
          rcases le_or_gt 0 d with hpos | hneg
          · left; have h := Int.natAbs_of_nonneg hpos
            have : (d : ℚ) = ((d.natAbs : ℤ) : ℚ) := by exact_mod_cast h.symm
            simpa using this
          · right; exact_mod_cast (by omega : d = -(d.natAbs : ℤ))
        have hd_eq : ((idx j : ℚ) - (idx i : ℚ)) = (d : ℚ) := by
          simp only [d]; push_cast; rfl
        rcases hsign with hs | hs
        · rw [show (p : ℚ) * (((M.c i j + M.c j i : ℤ) : ℚ) / ((idx j : ℚ) - (idx i : ℚ))) =
              ((M.c i j + M.c j i : ℤ) : ℚ) * ((p : ℚ) / (d.natAbs : ℚ)) by
            rw [hd_eq, hs]; ring]
          exact MemLocPow.mul_int _ hmem
        · rw [show (p : ℚ) * (((M.c i j + M.c j i : ℤ) : ℚ) / ((idx j : ℚ) - (idx i : ℚ))) =
              (-(M.c i j + M.c j i) : ℤ) * ((p : ℚ) / (d.natAbs : ℚ)) by
            rw [hd_eq, hs]; push_cast; ring]
          exact MemLocPow.mul_int _ hmem
      have hterm : poleCoeff M i * (z : ℚ) =
          ((a : ℚ) * (p : ℚ) ^ (k / p - 1)) * ((p : ℚ) * poleCoeff M i) := by
        have hzq : (z : ℚ) = (p : ℚ) ^ (k / p) * (a : ℚ) := by exact_mod_cast ha
        have hpow : (p : ℚ) ^ (k / p) = (p : ℚ) ^ (k / p - 1) * (p : ℚ) := by
          rw [← pow_succ, Nat.sub_add_cancel hm1]
        rw [hzq, hpow]; ring
      rw [hterm]
      have ha' : MemLocPow p (k / p - 1) ((p : ℚ) ^ (k / p - 1) * (a : ℚ)) := by
        have h1 := MemLocPow.of_int hp (z := (p : ℤ) ^ (k / p - 1) * a) (dvd_mul_right _ _)
        push_cast at h1; exact h1
      rw [mul_comm (a : ℚ)]
      simpa using MemLocPow.mul hp ha' hpe
    · -- Second term: `d_i * F'(i)` with `d_i ∈ ℤ` and `F'(i) ∈ p^(k/p - 1) ℤ_(p)`
      exact MemLocPow.mul_int (diag M i) (newtonPoly_deriv_memLocPow hp hper hmod hm1 (idx i))

end MellinBarriers
