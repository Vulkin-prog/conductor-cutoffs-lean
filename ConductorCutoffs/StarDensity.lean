module

public import ConductorCutoffs.ProfileDensity

/-! # The candidate maximizer and its first moment -/

namespace ConductorCutoffs.Profiles
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open scoped Topology

/-- The absolutely continuous maximizing profile at a fixed slope. -/
def starDensity (b z t : ℝ) (x : Ray) := b / (u x * (z*u x+t)^2)

variable {b z t : ℝ}

theorem tilt_pos (hz : 0 < z) (ht : 0 < z+t) (x : Ray) : 0 < z*u x+t :=
  by nlinarith [u_ge x]

theorem star_nonneg (hb : 0 ≤ b) (z t : ℝ) (x : Ray) : 0 ≤ starDensity b z t x :=
  div_nonneg hb (mul_nonneg (u_pos x).le (sq_nonneg _))

theorem star_meas (b z t : ℝ) : Measurable (starDensity b z t) :=
  measurable_const.div
    (u_meas.mul (((measurable_const.mul u_meas).add measurable_const).pow_const 2))

theorem star_mul (b z t : ℝ) (x : Ray) :
    starDensity b z t x * u x = b/(z*u x+t)^2 := by
  rw [starDensity,← div_div,mul_comm (b / u x / _),← mul_div_assoc,mul_div_cancel₀ _ (u_pos x).ne']

theorem star_formula (hb : 0 ≤ b) (hz : 0 < z) (ht : 0 < z+t) :
    Integrable (fun x ↦ b/(z*u x+t)^2) length ∧
    (∫ x, b/(z*u x+t)^2 ∂length) = b/(z*(z+t)) := by
  let G (x : ℝ) := (-b/z) * (z*x+t)⁻¹
  have hd : ∀ x ∈ Set.Ici (1:ℝ), HasDerivAt G (b/(z*x+t)^2) x := by
    intro x hx
    have hu := tilt_pos hz ht ⟨x,hx⟩
    change 0 < z*x+t at hu
    have H := ((((hasDerivAt_id' x).const_mul z).add_const t).inv hu.ne').const_mul (-b/z)
    convert H using 1
    field_simp
  have hn : ∀ x ∈ Set.Ioi (1:ℝ), 0 ≤ b/(z*x+t)^2 := fun _ _ ↦ by positivity
  have hl : Tendsto G atTop (𝓝 0) := by
    simp only [G,← div_eq_mul_inv]
    refine tendsto_const_nhds.div_atTop (tendsto_atTop.mpr ?_)
    intro d
    filter_upwards [eventually_ge_atTop ((d-t)/z)] with x hx
    linarith [(div_le_iff₀ hz).mp hx]
  constructor
  · have hi : IntegrableOn (fun x ↦ b/(z*x+t)^2) (Set.Ici (1:ℝ)) volume := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact integrableOn_Ioi_deriv_of_nonneg' hd hn hl
    exact (integrableOn_iff_comap_subtypeVal measurableSet_Ici).mp hi
  · rw [length]
    simp only [u]
    rw [integral_subtype_comap measurableSet_Ici (fun a : ℝ ↦ b/(z*a+t)^2),
      integral_Ici_eq_integral_Ioi,integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hl]
    simp [G,div_eq_mul_inv,mul_assoc,mul_comm]

end
end
end ConductorCutoffs.Profiles
