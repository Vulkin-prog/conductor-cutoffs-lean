module

public import ConductorCutoffs.StarDensity

/-! # The extremal profile exhausts the moment budget -/

namespace ConductorCutoffs.Profiles
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

def starMeasure (b z t : ℝ) :=
  length.withDensity (fun x ↦ ENNReal.ofReal (starDensity b z t x))

variable {b z t : ℝ}

theorem star_density_integrable (hb : 0 ≤ b) (hz : 0 < z) (ht : 0 < z+t) :
    Integrable (starDensity b z t) length := by
  refine (star_formula hb hz ht).1.mono' (star_meas b z t).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (star_nonneg hb z t x),← star_mul]
  exact le_mul_of_one_le_right (star_nonneg hb z t x) (u_ge x)

theorem star_finite (hb : 0 ≤ b) (hz : 0 < z) (ht : 0 < z+t) :
    IsFiniteMeasure (starMeasure b z t) :=
  isFiniteMeasure_withDensity_ofReal (star_density_integrable hb hz ht).hasFiniteIntegral

theorem star_first (hb : 0 ≤ b) (hz : 0 < z) (ht : 0 < z+t) :
    Integrable u (starMeasure b z t) ∧ moment (starMeasure b z t) = b/(z*(z+t)) := by
  have hm := (star_meas b z t).ennreal_ofReal
  have hs : ∀ᵐ x ∂length, ENNReal.ofReal (starDensity b z t x) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [moment,starMeasure,integrable_withDensity_iff_integrable_smul' hm hs,
    integral_withDensity_eq_integral_toReal_smul hm hs]
  simp only [smul_eq_mul,fun x ↦ ENNReal.toReal_ofReal (star_nonneg hb z t x),star_mul]
  exact star_formula hb hz ht

theorem g_star (hb : 0 ≤ b) (z t : ℝ) :
    g (starMeasure b z t) =ᵐ[length] starDensity b z t := by
  filter_upwards [length.rnDeriv_withDensity (star_meas b z t).ennreal_ofReal] with x hx
  rw [g,starMeasure,hx,ENNReal.toReal_ofReal (star_nonneg hb z t x)]

theorem singularPart_star (b z t : ℝ) : (starMeasure b z t).singularPart length = 0 :=
  length.singularPart_withDensity _

variable {ι : Type*} {c : ι → ℝ}

def star (hc : ∀ j, 0 ≤ c j) (hz : 0 < z) (ht : 0 < z+t) : Profile ι :=
  fun j ↦ ⟨starMeasure (c j) z t,star_finite (hc j) hz ht⟩

theorem star_eq (hc : ∀ j, 0 ≤ c j) (hz : 0 < z) (ht : 0 < z+t) (j : ι) :
    (star hc hz ht j : Measure Ray) = starMeasure (c j) z t := rfl

variable [Fintype ι]

theorem star_total (hc : ∀ j, 0 ≤ c j) (hz : 0 < z) (ht : 0 < z+t)
    (he : z*(z+t) = ∑ j, c j) : first (star hc hz ht) = 1 := by
  simp only [first,star_eq,fun j ↦ (star_first (hc j) hz ht).2,← Finset.sum_div]
  rw [← he,div_self (by positivity)]

theorem star_budget (hc : ∀ j, 0 ≤ c j) (hz : 0 < z) (ht : 0 < z+t)
    (he : z*(z+t) = ∑ j, c j) : InBudget (star hc hz ht) :=
  ⟨fun j ↦ (star_first (hc j) hz ht).1,(star_total hc hz ht he).le⟩

end
end
end ConductorCutoffs.Profiles
