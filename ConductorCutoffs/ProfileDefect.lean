module

public import ConductorCutoffs.StarMeasure
public import ConductorCutoffs.ProfileTrial

/-! # Completing the square for the entropy deficit -/

namespace ConductorCutoffs.Profiles
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

def tiltMass (z t : ℝ) (x : Ray) := z*u x+t

def kernel (b z t : ℝ) (x : Ray) := b/(u x*tiltMass z t x)

def square (b z t : ℝ) (μ : Measure Ray) (x : Ray) :=
  (√(tiltMass z t x*g μ x) - √(kernel b z t x))^2

def defect (b z t : ℝ) (μ : Measure Ray) :=
  (∫ x, tiltMass z t x ∂μ.singularPart length) + ∫ x, square b z t μ x ∂length

variable {b z t : ℝ} {μ : Measure Ray}

theorem tilt_integrable [IsFiniteMeasure μ] (hi : Integrable u μ) (z t : ℝ) :
    Integrable (tiltMass z t) μ :=
  (hi.const_mul z).add (integrable_const t)

theorem kernel_nonneg (hb : 0 ≤ b) (hz : 0 < z) (ht : 0 < z+t) (x : Ray) :
    0 ≤ kernel b z t x :=
  div_nonneg hb (mul_pos (u_pos x) (tilt_pos hz ht x)).le

theorem kernel_integrable (hb : 0 ≤ b) (hz : 0 < z) (ht : 0 < z+t) :
    Integrable (kernel b z t) length := by
  have hm : Measurable (kernel b z t) :=
    measurable_const.div (u_meas.mul ((measurable_const.mul u_meas).add measurable_const))
  let c := min z (z+t)
  have hc : 0 < c := lt_min hz ht
  refine (reference_finite (b/c)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (kernel_nonneg hb hz ht x),reference,div_div,
    kernel,tiltMass]
  have hu := u_pos x
  apply div_le_div_of_nonneg_left hb (by positivity)
  have hl : c * u x ≤ z*u x+t := by
    have h1 : c ≤ z := min_le_left ..
    have h2 : c ≤ z+t := min_le_right ..
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (u_ge x))]
  nlinarith [mul_le_mul_of_nonneg_left hl hu.le]

theorem kernel_price (b z t : ℝ) :
    (∫ x, kernel b z t x ∂length) = price b z (fun _ ↦ t) := by
  rw [price,← integral_const_mul]
  simp only [kernel,tiltMass,mul_one_div]

theorem square_formula (hb : 0 ≤ b) (hz : 0 < z) (ht : 0 < z+t) (μ : Measure Ray) (x : Ray) :
    square b z t μ x = tiltMass z t x*g μ x + kernel b z t x -
      2 * √(b*g μ x / u x) := by
  have hp : 0 < tiltMass z t x := tilt_pos hz ht x
  have hn := mul_nonneg hp.le (g_nonneg μ x)
  have he : tiltMass z t x * g μ x * kernel b z t x = b*g μ x/u x := by
    have := u_pos x
    rw [kernel]
    field_simp
  rw [square,sub_sq,sq_sqrt hn,sq_sqrt (kernel_nonneg hb hz ht x),mul_assoc,
    ← Real.sqrt_mul hn,he]
  ring

theorem square_zero_iff (hb : 0 ≤ b) (hz : 0 < z) (ht : 0 < z+t) (μ : Measure Ray) (x : Ray) :
    square b z t μ x = 0 ↔ g μ x = starDensity b z t x := by
  have hp : 0 < tiltMass z t x := tilt_pos hz ht x
  rw [square,sq_eq_zero_iff,sub_eq_zero,Real.sqrt_inj
    (mul_nonneg hp.le (g_nonneg μ x)) (kernel_nonneg hb hz ht x)]
  rw [← mul_left_cancel_iff_of_pos hp (b := g μ x) (c := starDensity b z t x)]
  have he : tiltMass z t x * starDensity b z t x = kernel b z t x := by
    have := u_pos x
    change tiltMass z t x * (b/(u x * tiltMass z t x ^ 2)) = b/(u x * tiltMass z t x)
    field_simp
  rw [he]

variable [IsFiniteMeasure μ]

theorem tilt_ac (hi : Integrable u μ) (z t : ℝ) :
    Integrable (fun x ↦ tiltMass z t x*g μ x) length := by
  have H := (integrable_withDensity_iff_integrable_smul' (μ.measurable_rnDeriv length)
      (μ.rnDeriv_lt_top length)).mp
    ((tilt_integrable hi z t).mono_measure (μ.withDensity_rnDeriv_le length))
  simpa only [smul_eq_mul,g,mul_comm] using H

theorem cross_integrable (hi : Integrable u μ) (hb : 0 ≤ b) :
    Integrable (fun x ↦ 2 * √(b*g μ x/u x)) length := by
  have H := Affinity.affinity_integrable (weighted_density hi) (reference_density hb)
  convert H using 1
  funext x
  have hu := u_pos x
  rw [weighted,reference,mul_assoc,← Real.sqrt_mul (mul_nonneg hu.le (g_nonneg μ x))]
  congr 2
  field_simp

theorem square_integrable (hi : Integrable u μ) (hb : 0 ≤ b) (hz : 0 < z) (ht : 0 < z+t) :
    Integrable (square b z t μ) length := by
  rw [funext (square_formula hb hz ht μ)]
  exact ((tilt_ac hi z t).add (kernel_integrable hb hz ht)).sub (cross_integrable hi hb)

end
end
end ConductorCutoffs.Profiles
