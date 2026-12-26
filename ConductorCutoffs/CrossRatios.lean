module

public import ConductorCutoffs.HeightSum
public import ConductorCutoffs.SmallHeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The mixed exponent bound of Theorem 9.1

The splitting scale may be less than one. Using real cutoffs eliminates
integer rounding and keeps the two geometric ranges independent.
-/

namespace ConductorCutoffs
open Real Finset

@[expose] public section
noncomputable section

/-- An absolute admissible constant for the rescaled height count. -/
def shellConstant := 1 + 16 * fourthConstant

theorem shellConstant_one : 1 ≤ shellConstant :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) fourthConstant_nonneg)

def crossConstant := 3 + 16 * shellConstant

theorem crossConstant_pos : 0 < crossConstant := by
  unfold crossConstant
  linarith [shellConstant_one]

def mixedSize (I J : ℝ) := I ^ (2/5 : ℝ) * J ^ (3/5 : ℝ)

theorem mixedSize_pow {I J : ℝ} (hi : 0 ≤ I) (hj : 0 ≤ J) :
    mixedSize I J ^ 10 = I ^ 4 * J ^ 6 := by
  rw [mixedSize, mul_pow, ← rpow_mul_natCast hi, ← rpow_mul_natCast hj,
    show (2/5 : ℝ) * (10 : ℕ) = (↑(4 : ℕ) : ℝ) by norm_num,
    show (3/5 : ℝ) * (10 : ℕ) = (↑(6 : ℕ) : ℝ) by norm_num, rpow_natCast, rpow_natCast]

theorem mixedSize_ge {I J : ℝ} (hi : 0 < I) (hj : 0 < J) : min I J ≤ mixedSize I J := by
  have hh := lt_min hi hj
  calc
    _ = (min I J) ^ (2/5 : ℝ) * (min I J) ^ (3/5 : ℝ) := by
      rw [← rpow_add hh, show (2/5 : ℝ)+3/5 = 1 by norm_num, rpow_one]
    _ ≤ _ := mul_le_mul (rpow_le_rpow hh.le (min_le_left _ _) (by norm_num))
      (rpow_le_rpow hh.le (min_le_right _ _) (by norm_num)) (by positivity) (by positivity)

theorem threshold_scale {D I J : ℝ} (hD : 0 < D) (hi : 0 ≤ I) (hj : 0 ≤ J) :
    D ^ 5 * (mixedSize I J / √D) ^ 10 = I ^ 4 * J ^ 6 := by
  have he : (√D)^10 = D^5 := by rw [show 10 = 2*5 by rfl, pow_mul, sq_sqrt hD.le]
  rw [div_pow, mixedSize_pow hi hj, he]
  field_simp

variable {A I J : Finset ℚ} {D T : ℝ}

theorem threshold_filter (I J : Finset ℚ) (K : ℝ) :
    (((offDiagPairs I J).filter (fun p ↦ (height p.1 p.2 : ℝ) ≤ K)).card : ℝ) =
      edges I J (nearAt K) := by
  rw [offDiagPairs, filter_filter, edges_card]

theorem RatioBound.scaled (h : RatioBound A D) (hi : I ⊆ A) (hj : J ⊆ A)
    (ht : 0 < T) (he : D^5*T^10 = (I.card : ℝ)^4 * (J.card : ℝ)^6)
    (z : ℝ) (hz : 1 ≤ z) :
    edges I J (nearAt (z^4*T)) ≤ shellConstant * D * T * T * z^3 := by
  have hD := h.positive
  have hz' := zero_lt_one.trans_le hz
  have hs := zero_lt_one.trans_le shellConstant_one
  have hc : 16 * fourthConstant ≤ shellConstant^8 :=
    le_trans (le_add_of_nonneg_left zero_le_one) (le_self_pow₀ shellConstant_one (by decide))
  apply (pow_le_pow_iff_left₀ (edges_nonneg _ _ _) (by positivity) (by decide : 8 ≠ 0)).mp
  refine (h.threshold hi hj (by positivity)).trans ?_
  calc
    _ = (16 * fourthConstant) * (D^3 * ((I.card : ℝ)^4 * (J.card : ℝ)^6) * (z^4*T)^6) := by ring
    _ ≤ shellConstant^8 * (D^3 * ((I.card : ℝ)^4 * (J.card : ℝ)^6) * (z^4*T)^6) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← he]; ring

theorem RatioBound.off_height (h : RatioBound A D) (hi : I ⊆ A) (hj : J ⊆ A)
    (ht : 0 < T) (he : D^5*T^10 = (I.card : ℝ)^4 * (J.card : ℝ)^6) :
    ∑ p ∈ offDiagPairs I J, heightKernel p.1 p.2 ≤ (2 + 16 * shellConstant) * (D * T) := by
  have hd := h.positive
  have hs := zero_lt_one.trans_le shellConstant_one
  have hb (z : ℝ) (hz : 1 ≤ z) :
      (((offDiagPairs I J).filter (fun p ↦ (height p.1 p.2 : ℝ) ≤ z^4*T)).card : ℝ) ≤
        shellConstant * D * T * T * z^3 := by
    rw [threshold_filter]
    exact h.scaled hi hj ht he z hz
  have hh := reciprocal_tail (offDiagPairs I J) (fun p ↦ (height p.1 p.2 : ℝ)) ht
    (by positivity : 0 ≤ shellConstant * D * T) hb
  rw [← sum_filter_add_sum_filter_not _ (fun p ↦ (height p.1 p.2 : ℝ) ≤ T)]
  simp only [not_le]
  exact (add_le_add (h.small_height hi hj ht.le) hh).trans_eq (by ring)

/-- Equation (cross-ratios) in both orientations, including the diagonal.
There is no ordering or nonemptiness restriction on the two subsets. -/
theorem RatioBound.cross (h : RatioBound A D) (hi : I ⊆ A) (hj : J ⊆ A) :
    ∑ v ∈ I, ∑ u ∈ J, heightKernel v u ≤
      crossConstant * √D * mixedSize I.card J.card := by
  rcases I.eq_empty_or_nonempty with h0 | hI
  · simp [h0,mixedSize, zero_rpow (by norm_num : (2/5:ℝ) ≠ 0)]
  rcases J.eq_empty_or_nonempty with h0 | hJ
  · simp [h0,mixedSize, zero_rpow (by norm_num : (3/5:ℝ) ≠ 0)]
  have hp : (0 : ℝ) < I.card := by exact_mod_cast card_pos.mpr hI
  have hq : (0 : ℝ) < J.card := by exact_mod_cast card_pos.mpr hJ
  have hd := h.positive
  have hg := one_le_sqrt.mpr h.one
  let T := mixedSize I.card J.card / √D
  have hm := mixedSize_ge hp hq
  have hm' := (lt_min hp hq).trans_le hm
  have ht : 0 < T := by unfold T; positivity
  have ht' : D*T = √D * mixedSize I.card J.card := by
    unfold T
    rw [← mul_div_assoc, div_eq_iff (by positivity)]
    rw [mul_right_comm (√D), ← sq, sq_sqrt hd.le]
  have h1 := h.off_height hi hj ht (threshold_scale hd hp.le hq.le)
  rw [ht'] at h1
  have hh : ∑ u ∈ I ∩ J, heightKernel u u ≤ √D * mixedSize I.card J.card := by
    rw [sum_congr rfl (fun u hu ↦ heightKernel_self (h.pos _ (hi (mem_inter.mp hu).1))),
      sum_const, nsmul_eq_mul, mul_one]
    refine le_trans ?_ (hm.trans (le_mul_of_one_le_left hm'.le hg))
    exact le_min (Nat.cast_le.mpr (card_le_card inter_subset_left))
      (Nat.cast_le.mpr (card_le_card inter_subset_right))
  rw [← sum_product I J (fun p ↦ heightKernel p.1 p.2), split_diagonal]
  exact (add_le_add h1 hh).trans_eq (by unfold crossConstant; ring)

end
end
end ConductorCutoffs
