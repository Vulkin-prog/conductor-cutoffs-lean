module

public import ConductorCutoffs.ProfileMonotone

/-! # Range, endpoints and symmetry of the mass parameter -/

namespace ConductorCutoffs.Profiles
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open scoped Topology

theorem slope_cont : Continuous (slope 1) := by
  unfold slope
  fun_prop

theorem uniform_star {t c : ℝ} (hc : 0 < c) (hl : c ≤ slope 1 t)
    (hu : c ≤ slope 1 t+t) (x : Ray) :
    ‖starDensity 1 (slope 1 t) t x‖ ≤ reference (1/c^2) x := by
  rw [Real.norm_of_nonneg (star_nonneg zero_le_one _ _ x),reference,div_div,starDensity]
  have hx := u_pos x
  have hh : c*u x ≤ slope 1 t*u x + t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (u_ge x))]
  apply one_div_le_one_div_of_le (by positivity)
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hh 2).trans
    (le_mul_of_one_le_left (sq_nonneg _) (u_ge x))

theorem h_cont : Continuous h := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [funext h_eq]
  let c := min (slope 1 s) (slope 1 s+s)/2
  have hp := lt_min (slope_pos one_pos s) (slope_add_pos one_pos s)
  have hc : 0 < c := half_pos hp
  have h1 : c < slope 1 s := lt_of_lt_of_le (half_lt_self hp) (min_le_left ..)
  have h2 : c < slope 1 s+s := lt_of_lt_of_le (half_lt_self hp) (min_le_right ..)
  refine continuousAt_of_dominated
    (Eventually.of_forall fun _ ↦ (star_meas ..).aestronglyMeasurable) ?_
    (reference_finite (1/c^2)) (ae_of_all _ fun x ↦ ?_)
  · filter_upwards [slope_cont.continuousAt.eventually (lt_mem_nhds h1),
      (slope_cont.add continuous_id).continuousAt.eventually (lt_mem_nhds h2)] with t ht hu
    exact ae_of_all _ (uniform_star hc (le_of_lt ht) (le_of_lt hu))
  · have hh := tilt_pos (slope_pos one_pos s) (slope_add_pos one_pos s) x
    have := u_pos x
    exact continuousAt_const.div
      (continuousAt_const.mul (((slope_cont.continuousAt.mul continuousAt_const).add
        continuousAt_id).pow 2)) (by change u x * (slope 1 s*u x+s)^2 ≠ 0; positivity)

theorem slope_neg (t : ℝ) : slope 1 (-t) = slope 1 t + t := by
  unfold slope
  rw [neg_sq]
  ring

theorem intensity_neg (t : ℝ) : intensity (-t) = intensity t := by
  by_cases ht : t = 0
  · simp [ht]
  have he : slope 1 t+t = (slope 1 t)⁻¹ :=
    eq_inv_of_mul_eq_one_right (slope_eq one_pos t)
  rw [intensity,intensity,price_at_slope (neg_ne_zero.mpr ht),price_at_slope ht,
    slope_neg,he,Real.log_inv]
  ring

theorem h_neg (t : ℝ) : h (-t) = 1 - h t := by
  by_cases ht : t = 0
  · rw [ht,neg_zero,h_zero]
    norm_num
  have he := intensity_neg t
  rw [intensity_eq,intensity_eq,slope_neg] at he
  exact mul_left_cancel₀ ht (by linarith)

theorem h_lt_one (t : ℝ) : h t < 1 := by
  have H := h_pos (-t)
  rw [h_neg] at H
  exact sub_pos.mp H

theorem h_top : Tendsto h atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall h_nonneg) ?_
    (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change h t ≤ 1/t
  rw [le_div_iff₀ ht]
  linarith [intensity_eq t,intensity_le t,slope_pos one_pos t]

theorem h_bot : Tendsto h atBot (𝓝 1) := by
  have H := (tendsto_const_nhds (x := (1:ℝ))).sub (h_top.comp tendsto_neg_atBot_atTop)
  simpa only [Function.comp_def,h_neg,sub_sub_cancel,sub_zero] using H

theorem h_range : Set.range h = Set.Ioo 0 1 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    exact ⟨h_pos t,h_lt_one t⟩
  · intro r hr
    obtain ⟨s,hs⟩ := (h_top.eventually (gt_mem_nhds hr.1)).exists
    obtain ⟨t,ht⟩ := (h_bot.eventually (lt_mem_nhds hr.2)).exists
    exact intermediate_value_univ s t h_cont ⟨hs.le,ht.le⟩

end
end
end ConductorCutoffs.Profiles
