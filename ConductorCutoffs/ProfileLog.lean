module

public import ConductorCutoffs.ProfileRange
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Two global estimates for the logarithm in the one-class profile -/

namespace ConductorCutoffs.Profiles
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Finset

def halfLog (x : ℝ) := 1/2 * log ((1+x)/(1-x))

variable {x : ℝ}

theorem log_lower (hx : 0 ≤ x) (hx' : x < 1) :
    x + x^3/3 + x^5/5 ≤ halfLog x := by
  have H := Real.sum_range_le_log_div hx hx' 3
  norm_num [Finset.sum_range_succ,halfLog] at H ⊢
  linarith

theorem log_upper (hx : 0 ≤ x) (hx' : x < 1) :
    halfLog x ≤ x + x^3/3 + x^5/(5*(1-x^2)) := by
  let G (y : ℝ) := y^5/(5*(1-y^2)) - (halfLog y - (y+y^3/3))
  have hd : ∀ y ∈ Set.Icc 0 x, HasDerivAt G (2*y^6/(5*(1-y^2)^2)) y := by
    intro y hy
    have hu := hy.2.trans_lt hx'
    have hv := hy.1
    have hpos : 0 < 1-y^2 := by nlinarith
    have H := Real.hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range
      2 (by linarith : -1 < y) hu
    norm_num [Finset.sum_range_succ] at H
    have H' := ((hasDerivAt_pow 5 y).div
      (((hasDerivAt_const _ (1:ℝ)).sub (hasDerivAt_pow 2 y)).const_mul 5)
      (by change 5*(1-y^2) ≠ 0; positivity)).sub H
    convert H' using 1
    · rfl
    norm_num [Pi.sub_apply]
    field_simp
    ring
  have hm : MonotoneOn G (Set.Icc 0 x) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
      (fun y hy ↦ (hd _ hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hd _ (interior_subset hy)).hasDerivWithinAt) (fun y _ ↦ ?_)
    positivity
  have H := hm (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  have h0 : G 0 = 0 := by norm_num [G,halfLog]
  rw [h0] at H
  unfold G at H
  linarith

/-- Auxiliary positive parameter for t > 0. -/
theorem parameter_pos {t : ℝ} (ht : 0 < t) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ slope 1 t = (1-x)/(1+x) ∧ t*(1-x^2) = 4*x := by
  let z := slope 1 t
  have hz : 0 < z := slope_pos one_pos t
  have he : z*(z+t) = 1 := slope_eq one_pos t
  have hu : z < 1 := by nlinarith
  let x := (1-z)/(1+z)
  have h1 : 0 < x := div_pos (by linarith) (by linarith)
  have h2 : x < 1 := (div_lt_one (by linarith : 0 < 1+z)).mpr (by linarith)
  have hp : x*(1+z) = 1-z := div_mul_cancel₀ _ (by positivity)
  have hq : z*(1+x) = 1-x := by linarith
  refine ⟨x,h1,h2,(eq_div_iff (by positivity)).mpr hq,?_⟩
  have h3 : z+t = (1+x)/(1-x) :=
    (eq_div_iff (by linarith)).mpr (by rw [← hq,← mul_assoc,mul_comm (z+t),he,one_mul])
  have h4 : z = (1-x)/(1+x) := (eq_div_iff (by positivity)).mpr hq
  rw [h4] at h3
  have h5 : 0 < 1-x := by linarith
  field_simp at h3
  linarith

end
end
end ConductorCutoffs.Profiles
