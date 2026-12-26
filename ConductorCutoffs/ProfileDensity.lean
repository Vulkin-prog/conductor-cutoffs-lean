module

public import ConductorCutoffs.ProfileRay
public import ConductorCutoffs.AffinityRange

/-! # The weighted Lebesgue decomposition for one prime class -/

namespace ConductorCutoffs.Profiles
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Affinity

def g (μ : Measure Ray) (x : Ray) := (μ.rnDeriv length x).toReal

def weighted (μ : Measure Ray) (x : Ray) := u x * g μ x

def singular (μ : Measure Ray) :=
  (μ.singularPart length).withDensity (fun x ↦ ENNReal.ofReal (u x))

def term (b : ℝ) (μ : Measure Ray) :=
  2 * ∫ x, √(b * g μ x / u x) ∂length

variable {μ : Measure Ray} {b : ℝ}

theorem g_meas (μ : Measure Ray) : Measurable (g μ) :=
  (μ.measurable_rnDeriv length).ennreal_toReal

theorem g_nonneg (μ : Measure Ray) (x : Ray) : 0 ≤ g μ x := ENNReal.toReal_nonneg

theorem reference_density (hb : 0 ≤ b) : Density length (reference b) :=
  ⟨measurable_const.div (u_meas.pow_const 2),fun _ ↦ div_nonneg hb (sq_nonneg _),reference_finite _⟩

theorem singular_singular (μ : Measure Ray) : singular μ ⟂ₘ length :=
  (μ.mutuallySingular_singularPart length).mono_ac (withDensity_absolutelyContinuous _ _) .rfl

theorem singular_finite (h : Integrable u μ) : IsFiniteMeasure (singular μ) :=
  isFiniteMeasure_withDensity_ofReal (h.mono_measure (μ.singularPart_le length)).hasFiniteIntegral

variable [IsFiniteMeasure μ]

theorem weighted_density (h : Integrable u μ) : Density length (weighted μ) := by
  refine ⟨u_meas.mul (g_meas μ),fun x ↦ mul_nonneg (u_pos x).le (g_nonneg μ x),?_⟩
  have H := (integrable_withDensity_iff_integrable_smul' (μ.measurable_rnDeriv length)
      (μ.rnDeriv_lt_top length)).mp (h.mono_measure (μ.withDensity_rnDeriv_le length))
  change Integrable (fun x ↦ u x * g μ x) length
  simpa only [smul_eq_mul,g,mul_comm] using H

theorem affinity_eq (μ : Measure Ray) (b : ℝ) :
    value length (weighted μ) (reference b) = term b μ := by
  rw [value,term,← integral_const_mul]
  congr 1
  funext x
  have hu := u_pos x
  rw [weighted,reference,mul_assoc,← Real.sqrt_mul (mul_nonneg hu.le (g_nonneg μ x))]
  congr 2
  field_simp

theorem singular_integral (μ : Measure Ray) (t : Ray → ℝ) :
    (∫ x, t x ∂singular μ) = ∫ x, u x * t x ∂μ.singularPart length := by
  rw [singular,integral_withDensity_eq_integral_toReal_smul u_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [fun x ↦ ENNReal.toReal_ofReal (u_pos x).le,smul_eq_mul]

theorem weighted_integral (h : Integrable u μ) {t : Ray → ℝ} {e : ℝ}
    (ht : Between e t) (he : 0 < e) :
    (∫ x, weighted μ x * t x ∂length) + (∫ x, t x ∂singular μ) = ∫ x, u x * t x ∂μ := by
  have hj : Integrable (fun x ↦ u x * t x) μ :=
    h.mul_bdd ht.meas.aestronglyMeasurable (ae_of_all _ (ht.norm he))
  have hs := integral_add_measure (hj.mono_measure (μ.withDensity_rnDeriv_le length))
    (hj.mono_measure (μ.singularPart_le length))
  rw [μ.rnDeriv_add_singularPart length,
    integral_withDensity_eq_integral_toReal_smul (μ.measurable_rnDeriv length)
      (μ.rnDeriv_lt_top length)] at hs
  rw [hs,singular_integral]
  simp only [weighted,g,smul_eq_mul,mul_comm,mul_assoc]

end
end
end ConductorCutoffs.Profiles
