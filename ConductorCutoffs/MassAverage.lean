module

public import ConductorCutoffs.DivisorMass
import Mathlib.Analysis.PSeries

/-! # The supply of integers of bounded divisor mass -/

namespace ConductorCutoffs.Examples
open Finset FreeNumerator Real
open scoped Classical

@[expose] public section
noncomputable section

def baseSeries := ∑' d : ℕ, 1 / (d:ℝ)^(3/2:ℝ)
def cap := 1000 * (1+baseSeries)
def Good (n : ℕ) := mass n ≤ cap

theorem series_nn : 0 ≤ baseSeries := tsum_nonneg fun _ ↦ by positivity
theorem cap_ge : 1 ≤ cap := by unfold cap; linarith [series_nn]
theorem cap_pos : 0 < cap := zero_lt_one.trans_le cap_ge

variable {X Y : ℝ} {S : Finset ℕ}

theorem mass_average (hx : 0 ≤ X) :
    ∑ n ∈ upto X, mass n ≤ X * baseSeries := by
  have ht := summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)
  rw [show (∑ n ∈ upto X, mass n) =
    ∑ d ∈ upto X, ∑ _ ∈ upto (X/d), (√(d:ℝ))⁻¹ from
      split_factors hx (fun _ d ↦ (√(d:ℝ))⁻¹)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (ht.sum_le_tsum (upto X) (fun _ _ ↦ by positivity)) hx)
  rw [mul_sum]
  refine sum_le_sum fun d hd ↦ ?_
  have hp := upto_pos hd
  rw [sum_const,nsmul_eq_mul,upto,Nat.card_Ioc,Nat.sub_zero]
  refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ X/d))
    (by positivity : 0 ≤ (√(d:ℝ))⁻¹)).trans_eq ?_
  have he : (d:ℝ)^(3/2:ℝ) = d * √(d:ℝ) := by
    rw [sqrt_eq_rpow,show (3:ℝ)/2 = 1+1/2 by norm_num,rpow_add (by positivity),rpow_one]
  rw [he]
  ring

theorem enough (hx : 0 ≤ X) (hs : S ⊆ upto (2*X)) :
    (S.card:ℝ) ≤ ((S.filter Good).card:ℝ) + X/500 := by
  have hh : (S.card:ℝ) * cap ≤ ((S.filter Good).card:ℝ) * cap + ∑ n ∈ S, mass n := by
    rw [← nsmul_eq_mul,← sum_const,← nsmul_eq_mul,← sum_const,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun n _ ↦ ?_
    split
    · exact le_add_of_nonneg_right (mass_nn _)
    · next h => rw [zero_add]; exact le_of_not_ge h
  have hu := (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ mass_nn _)).trans
    (mass_average (by positivity : 0 ≤ 2*X))
  apply le_of_mul_le_mul_right _ cap_pos
  rw [add_mul]
  have hv : 2*X*baseSeries ≤ X/500*cap := by unfold cap; linarith
  linarith

theorem half_box (hx : 1/2 ≤ X) : X/2 ≤ ((box X).card:ℝ) := by
  have hp : 0 ≤ X := by linarith
  rw [box,Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono (by linarith : X ≤ 2*X))]
  have hl := Nat.floor_le hp
  have hu := Nat.lt_floor_add_one (2*X)
  by_cases hh : 2 ≤ X
  · linarith
  have h2 : (1:ℝ) ≤ ⌊2*X⌋₊ := Nat.one_le_cast.mpr (Nat.le_floor (by push_cast; linarith))
  rcases le_or_gt 1 X with h|h
  · have h3 : (2:ℝ) ≤ ⌊2*X⌋₊ := by
      exact_mod_cast (show 2 ≤ ⌊2*X⌋₊ from Nat.le_floor (by push_cast; linarith))
    have h4 : (⌊X⌋₊:ℝ) ≤ 1 := by
      exact_mod_cast (show ⌊X⌋₊ ≤ 1 from Nat.lt_succ_iff.mp
        (by rw [Nat.floor_lt hp]; push_cast; linarith))
    linarith
  · rw [Nat.floor_eq_zero.mpr h,Nat.cast_zero]
    linarith

def partners (X : ℝ) := (box X).filter Good

theorem partner_count (hx : 1/2 ≤ X) : X/3 ≤ ((partners X).card:ℝ) := by
  have hb := enough (by linarith : 0 ≤ X) (Sieve.box_upto X)
  unfold partners
  linarith [half_box hx]

end
end
end ConductorCutoffs.Examples
