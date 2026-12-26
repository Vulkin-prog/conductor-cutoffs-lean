module

public import ConductorCutoffs.Multiplicity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The single-center estimate from Theorem 9.1

The sets of numerators and denominators can be sparse. All pairs of
representatives may be counted, including nonprimitive ones.
-/

namespace ConductorCutoffs
open Real Finset

@[expose] public section
noncomputable section

variable {A : Finset ℚ} {D L R : ℝ} {t : ℚ}

theorem three_quarters {x : ℝ} (hx : 0 ≤ x) : (x ^ (3 / 4 : ℝ)) ^ 4 = x ^ 3 := by
  rw [← rpow_mul_natCast hx, show (3/4 : ℝ) * (4 : ℕ) = (↑(3 : ℕ) : ℝ) by norm_num,
    rpow_natCast]

theorem balance_rectangle (hd : 0 ≤ D) (hr : 0 ≤ R) (he : R ≤ L) :
    √(D * L) * R ≤ √D * (L*R) ^ (3 / 4 : ℝ) := by
  have hl := hr.trans he
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
  rw [mul_pow, mul_pow, three_quarters (by positivity), show 4 = 2 * 2 by rfl,
    pow_mul, sq_sqrt (by positivity), pow_mul (√D), sq_sqrt hd]
  calc
    _ = D ^ 2 * L ^ 2 * R ^ 3 * R := by ring
    _ ≤ D ^ 2 * L ^ 2 * R ^ 3 * L := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

theorem RatioBound.rectangle (h : RatioBound A D) (ht : 0 < t)
    {H S : Finset ℕ} (hH : ∀ m ∈ H, 0 < m) (hS : ∀ n ∈ S, 0 < n) :
    edges H S (fun m n ↦ gridPoint t m n ∈ A) ≤
      H.card + (S.card : ℝ) + √D * ((H.card : ℝ) * S.card) ^ (3/4 : ℝ) := by
  have hd := h.positive.le
  rcases le_total S.card H.card with hs | hl
  · have hh := incidence_bound H S (fun m n ↦ gridPoint t m n ∈ A) hd
      (fun j hj k hk he ↦ h.common_denominators ht hH (hS j hj) (hS k hk) he)
    exact hh.trans (add_le_add (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (balance_rectangle hd (Nat.cast_nonneg _) (by exact_mod_cast hs)))
  · rw [edges_swap]
    have hh := incidence_bound S H (fun n m ↦ gridPoint t m n ∈ A) hd
      (fun j hj k hk he ↦ h.common_numerators ht hS (hH j hj) (hH k hk) he)
    rw [mul_comm (H.card : ℝ)]
    exact hh.trans (add_le_add (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (balance_rectangle hd (Nat.cast_nonneg _) (by exact_mod_cast hl)))

/-- Positive integers not exceeding a real cutoff. -/
def positiveBox (L : ℝ) := Icc 1 ⌊L⌋₊

theorem mem_positiveBox (m : ℕ) (hl : 0 ≤ L) : m ∈ positiveBox L ↔ 0 < m ∧ (m : ℝ) ≤ L := by
  rw [positiveBox, mem_Icc, Nat.le_floor_iff hl]
  rfl

theorem positiveBox_card (hl : 0 ≤ L) : ((positiveBox L).card : ℝ) ≤ L := by
  rw [positiveBox, Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.floor_le hl

/-- Count elements with at least one admissible representation. -/
theorem RatioBound.one_center (h : RatioBound A D) (ht : 0 < t)
    (hl : 0 ≤ L) (hr : 0 ≤ R) (B : Finset ℚ) (hs : B ⊆ A)
    (hrepr : ∀ v ∈ B, ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (m : ℝ) ≤ L ∧ (n : ℝ) ≤ R ∧
      gridPoint t m n = v) :
    (B.card : ℝ) ≤ L + R + √D * (L * R) ^ (3/4 : ℝ) := by
  have hc := h.rectangle ht
    (fun m hm ↦ ((mem_positiveBox m hl).mp hm).1)
    (fun n hn ↦ ((mem_positiveBox n hr).mp hn).1)
  rw [edges_card] at hc
  refine le_trans ?_ (hc.trans ?_)
  · apply Nat.cast_le.mpr
    apply card_le_card_of_surjOn (fun p ↦ gridPoint t p.1 p.2)
    intro v hv
    obtain ⟨m,n,hm,hn,hm',hn',he⟩ := hrepr v hv
    exact ⟨(m,n), mem_filter.mpr ⟨mem_product.mpr ⟨(mem_positiveBox _ hl).mpr ⟨hm,hm'⟩,
      (mem_positiveBox _ hr).mpr ⟨hn,hn'⟩⟩, he.symm ▸ hs hv⟩, he⟩
  · have hL := positiveBox_card hl
    have hR := positiveBox_card hr
    exact add_le_add (add_le_add hL hR)
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
        (mul_le_mul hL hR (Nat.cast_nonneg _) hl) (by norm_num)) (sqrt_nonneg _))

end
end
end ConductorCutoffs
