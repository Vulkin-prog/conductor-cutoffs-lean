module

public import ConductorCutoffs.ProfileEnvelope

/-! # Both constants in the global quartic enclosure are best possible -/

namespace ConductorCutoffs.Profiles
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open scoped Topology

theorem intensity_top : Tendsto intensity atTop (𝓝 0) := by
  have H := ((Real.tendsto_pow_log_div_mul_add_atTop (1/2) 0 1 (by norm_num)).comp
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))).const_mul (2:ℝ)
  have he : Tendsto (fun t : ℝ ↦ 2*(log (2*t)/t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,pow_one,add_zero,← mul_assoc,one_div,
      inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_mul,mul_zero] using H
  refine squeeze_zero' ?_ ?_ he
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [intensity_eq]
    exact add_nonneg (slope_pos one_pos t).le (mul_nonneg ht.le (h_nonneg t))
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    have hp : 0 < t := by linarith
    have hz := slope_pos one_pos t
    have hl := slope_add_pos one_pos t
    have hs : slope 1 t + t ≤ 2*t := by nlinarith [slope_eq one_pos t]
    have hu : slope 1 t = (slope 1 t + t)⁻¹ :=
      eq_inv_of_mul_eq_one_left (slope_eq one_pos t)
    rw [intensity,price_at_slope hp.ne',hu,Real.log_inv,neg_mul_neg,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.log_le_log hl hs) hp.le)
      (by norm_num)

/-- A sequence of interior masses witnesses sharpness of the uniform
upper bound on the gap. -/
theorem endpoint_constant :
    Tendsto (fun t ↦ gap (h t)/(h t-1/2)^4) atTop (𝓝 20) := by
  have hd := (h_top.sub_const (1/2)).pow 4
  have hg := ((((h_top.sub_const (1/2)).pow 2).const_mul (3:ℝ)).const_sub (2:ℝ)).sub
    (intensity_top.const_mul 2)
  have he := hg.div hd (by norm_num)
  simp only [gap,param]
  norm_num at he
  exact he

theorem best_constants (A B : ℝ) :
    (∀ r ∈ Set.Ioo (0:ℝ) 1, A*(r-1/2)^4 ≤ gap r ∧ gap r ≤ B*(r-1/2)^4) ↔
      A ≤ 81/20 ∧ 20 ≤ B := by
  constructor
  · intro H
    constructor
    · refine ge_of_tendsto centre_constant ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds
          (show (1/2:ℝ) ∈ Set.Ioo 0 1 by constructor <;> norm_num))] with r hn hr
      have hne : r-1/2 ≠ 0 := sub_ne_zero.mpr hn
      exact (le_div_iff₀ (by positivity)).mpr (H r hr).1
    · refine le_of_tendsto endpoint_constant ?_
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      have hne : h t-1/2 ≠ 0 := sub_ne_zero.mpr (by rw [← h_zero]; exact (h_strictAnti ht).ne)
      exact (div_le_iff₀ (by positivity)).mpr (H _ ⟨h_pos t,h_lt_one t⟩).2
  · rintro ⟨hA,hB⟩ r hr
    exact ⟨le_trans (mul_le_mul_of_nonneg_right hA (by positivity)) (quartic hr).1,
      le_trans (quartic hr).2.1 (mul_le_mul_of_nonneg_right hB (by positivity))⟩

end
end
end ConductorCutoffs.Profiles
