module

public import ConductorCutoffs.ProfileGap
public import ConductorCutoffs.ProfileSlope

/-! # Dependence of the maximum on the total prime density -/

namespace ConductorCutoffs.Profiles
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {B z t : ℝ}

theorem slope_scale (hB : 0 < B) (t : ℝ) :
    slope B t = √B * slope 1 (t/√B) := by
  let c := √B
  have hc : 0 < c := by unfold c; positivity
  have he : c^2 = B := Real.sq_sqrt hB.le
  let x := slope 1 (t/c)
  have hx : 0 < x := slope_pos one_pos _
  apply Eq.symm
  apply slope_unique hB (mul_pos hc hx)
  change c*x*(c*x+t) = B
  have h : x*(x+t/c) = 1 := slope_eq one_pos _
  calc
    _ = c^2 * (x*(x+t/c)) := by field_simp
    _ = B := by rw [he,h,mul_one]

theorem price_scale {c : ℝ} (hc : 0 < c) (z t : ℝ) :
    price (c^2) (c*z) (fun _ ↦ t) = c*price 1 z (fun _ ↦ t/c) := by
  rw [← kernel_price,← kernel_price,← integral_const_mul]
  congr 1
  funext x
  rw [kernel,kernel,tiltMass,tiltMass]
  have he : c*z*u x+t = c*(z*u x+t/c) := by field_simp
  rw [he]
  simp only [div_eq_mul_inv,mul_inv_rev]
  calc
    _ = (c^2*c⁻¹) * (1 * ((z*u x+t/c)⁻¹*(u x)⁻¹)) := by ring
    _ = _ := by rw [sq,mul_assoc c c,mul_inv_cancel₀ hc.ne',mul_one,div_eq_mul_inv]

theorem peak_scale (hB : 0 < B) (t : ℝ) :
    peak B (slope B t) t = √B * phi (t/√B) := by
  have hh := price_scale (Real.sqrt_pos.mpr hB) (slope 1 (t/√B)) t
  rw [Real.sq_sqrt hB.le] at hh
  rw [peak,slope_scale hB,hh,phi,peak,mul_add]

/-- At the maximizing slope, for every real tilt, the maximum scales
by the square root of the total prime density. -/
theorem maximum_scaled {ι : Type*} [Fintype ι] {b : ι → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hB : 0 < ∑ j, b j) (t : ℝ) :
    IsGreatest (Set.range (score b t)) (↑(√(∑ j, b j)*phi (t/√(∑ j, b j))) : EReal) := by
  rw [← peak_scale hB]
  refine ⟨⟨_,score_star hb (slope_pos hB t) (slope_add_pos hB t) (slope_eq hB t)⟩,?_⟩
  rintro _ ⟨ν,rfl⟩
  exact score_le hb (slope_pos hB t) (slope_add_pos hB t) ν

end
end
end ConductorCutoffs.Profiles
