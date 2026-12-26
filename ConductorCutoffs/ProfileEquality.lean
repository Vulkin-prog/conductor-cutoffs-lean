module

public import ConductorCutoffs.ProfileDefect

/-! # Vanishing deficit characterizes the maximizing measure -/

namespace ConductorCutoffs.Profiles
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {b z t : ℝ} {μ : Measure Ray}

theorem defect_nonneg (b : ℝ) (hz : 0 < z) (ht : 0 < z+t) (μ : Measure Ray) :
    0 ≤ defect b z t μ :=
  add_nonneg (integral_nonneg (fun x ↦ (tilt_pos hz ht x).le))
    (integral_nonneg (fun _ ↦ sq_nonneg _))

theorem defect_star (hb : 0 ≤ b) (hz : 0 < z) (ht : 0 < z+t) :
    defect b z t (starMeasure b z t) = 0 := by
  rw [defect,singularPart_star,integral_zero_measure,zero_add]
  have he : square b z t (starMeasure b z t) =ᵐ[length] fun _ ↦ 0 := by
    filter_upwards [g_star hb z t] with x hx
    exact (square_zero_iff hb hz ht _ _).mpr hx
  rw [integral_congr_ae he,integral_zero]

variable [IsFiniteMeasure μ]

theorem tilt_decomposition (hi : Integrable u μ) (z t : ℝ) :
    (∫ x, tiltMass z t x*g μ x ∂length) +
    (∫ x, tiltMass z t x ∂μ.singularPart length) = z*moment μ + t*μ.real Set.univ := by
  have H := integral_add_measure
    ((tilt_integrable hi z t).mono_measure (μ.withDensity_rnDeriv_le length))
    ((tilt_integrable hi z t).mono_measure (μ.singularPart_le length))
  rw [μ.rnDeriv_add_singularPart length,integral_withDensity_eq_integral_toReal_smul
    (μ.measurable_rnDeriv length) (μ.rnDeriv_lt_top length)] at H
  simp only [smul_eq_mul] at H
  conv_lhs =>
    lhs
    arg 2
    ext x
    rw [mul_comm]
  simp only [g]
  rw [← H]
  simp only [tiltMass,moment,integral_add (hi.const_mul z) (integrable_const t),
    integral_const_mul,integral_const,smul_eq_mul,mul_comm t]

theorem defect_formula (hi : Integrable u μ) (hb : 0 ≤ b) (hz : 0 < z) (ht : 0 < z+t) :
    defect b z t μ = z*moment μ + t*μ.real Set.univ + price b z (fun _ ↦ t) - term b μ := by
  have hj : Integrable (fun x ↦ tiltMass z t x * g μ x + kernel b z t x) length :=
    (tilt_ac hi z t).add (kernel_integrable hb hz ht)
  simp only [defect,square_formula hb hz ht]
  rw [integral_sub hj (cross_integrable hi hb),
    integral_add (tilt_ac hi z t) (kernel_integrable hb hz ht),kernel_price,
    integral_const_mul,term,← tilt_decomposition hi z t]
  ring

theorem eq_star_of_defect_zero (hi : Integrable u μ) (hb : 0 ≤ b) (hz : 0 < z) (ht : 0 < z+t)
    (h : defect b z t μ = 0) : μ = starMeasure b z t := by
  have hs : Integrable (tiltMass z t) (μ.singularPart length) :=
    (tilt_integrable hi z t).mono_measure (μ.singularPart_le length)
  have hp : 0 ≤ tiltMass z t := fun x ↦ (tilt_pos hz ht x).le
  have hk : 0 ≤ square b z t μ := fun _ ↦ sq_nonneg _
  rw [defect,add_eq_zero_iff_of_nonneg (integral_nonneg hp) (integral_nonneg hk)] at h
  have hsing : μ.singularPart length = 0 := by
    have hpos := integral_pos_iff_support_of_nonneg hp hs
    have hsupp : Function.support (tiltMass z t) = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ (tilt_pos hz ht x).ne'
    rw [hsupp,h.1] at hpos
    exact Measure.measure_univ_eq_zero.mp (nonpos_iff_eq_zero.mp (le_of_not_gt fun H ↦
      (lt_irrefl _) (hpos.mpr H)))
  have he := (integral_eq_zero_iff_of_nonneg hk
    (square_integrable hi hb hz ht)).mp h.2
  refine (μ.withDensity_rnDeriv_eq length ((μ.singularPart_eq_zero length).mp hsing)).symm.trans ?_
  apply withDensity_congr_ae
  filter_upwards [he,μ.rnDeriv_lt_top length] with x hx hfin
  have hh := (square_zero_iff hb hz ht μ x).mp hx
  rw [← hh,g,ENNReal.ofReal_toReal hfin.ne]

end
end
end ConductorCutoffs.Profiles
