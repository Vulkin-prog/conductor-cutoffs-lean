module

public import ConductorCutoffs.ProfileMaximum

/-! # Closed form of the boundary integral, including negative t -/

namespace ConductorCutoffs.Profiles
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open scoped Topology

/-- Positive solution of `z(z+t) = B` for total intensity B. -/
def slope (B t : ℝ) := (√(t^2+4*B)-t)/2

def phi (t : ℝ) := peak 1 (slope 1 t) t

variable {B z t : ℝ}

theorem slope_pos (hB : 0 < B) (t : ℝ) : 0 < slope B t := by
  have H := Real.sq_sqrt (by positivity : 0 ≤ t^2+4*B)
  have := Real.sqrt_nonneg (t^2+4*B)
  unfold slope
  nlinarith

theorem slope_eq (hB : 0 < B) (t : ℝ) : slope B t * (slope B t+t) = B := by
  unfold slope
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ t^2+4*B)]

theorem slope_add_pos (hB : 0 < B) (t : ℝ) : 0 < slope B t+t :=
  pos_of_mul_pos_right ((slope_eq hB t).symm ▸ hB) (slope_pos hB t).le

theorem slope_unique (hB : 0 < B) (hz : 0 < z) (he : z*(z+t) = B) : z = slope B t := by
  have hp := add_pos hz (slope_add_pos hB t)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (z-slope B t)*(z+(slope B t+t)) = 0 by
    nlinarith [slope_eq hB t])).resolve_right hp.ne')

theorem slope_zero (hB : 0 < B) : slope B 0 = √B := by
  symm
  apply slope_unique hB (by positivity)
  rw [add_zero,Real.mul_self_sqrt hB.le]

theorem price_zero (B z : ℝ) : price B z (fun _ ↦ 0) = B/z := by
  rw [← kernel_price,← reference_mass (B/z)]
  congr 1
  funext x
  rw [kernel,tiltMass,add_zero,reference,div_div]
  ring

theorem price_formula (B : ℝ) (hz : 0 < z) (hp : 0 < z+t) (ht : t ≠ 0) :
    price B z (fun _ ↦ t) = B*((log (z+t) - log z)/t) := by
  let G (x : ℝ) := -log (z+t/x)/t
  have hd : ∀ x ∈ Set.Ici (1:ℝ), HasDerivAt G (1/(x*(z*x+t))) x := by
    intro x hx
    have hu : 1 ≤ x := hx
    have hx' : 0 < x := by linarith
    have hv : 0 < z*x+t := by nlinarith
    have hg : 0 < z+t/x := by rw [add_div' _ _ _ hx'.ne']; exact div_pos hv hx'
    have h1 : HasDerivAt (fun y ↦ z + t/y) (0 + (0*x-t*1)/x^2) x := by
      exact (hasDerivAt_const _ _).add ((hasDerivAt_const _ _).div (hasDerivAt_id' x) hx'.ne')
    have H := ((h1.log hg.ne').neg).div_const t
    convert H using 1
    simp only [zero_mul,mul_one,zero_sub,zero_add]
    rw [add_div' _ _ _ hx'.ne']
    field_simp
  have hn : ∀ x ∈ Set.Ioi (1:ℝ), 0 ≤ 1/(x*(z*x+t)) := by
    intro x hx
    have hu : 1 < x := hx
    have hv : 0 < z*x+t := by nlinarith
    have : 0 < x := by linarith
    positivity
  have hl : Tendsto G atTop (𝓝 (-log z/t)) := by
    have H : Tendsto (fun x : ℝ ↦ z+t/x) atTop (𝓝 z) := by
      simpa only [add_zero,id_eq] using (tendsto_const_nhds (x := z)).add
        ((tendsto_const_nhds (x := t)).div_atTop (tendsto_id (α := ℝ)))
    exact (H.log hz.ne').neg.div_const t
  rw [price,length]
  simp only [u]
  rw [integral_subtype_comap measurableSet_Ici (fun a : ℝ ↦ 1/(a*(z*a+t))),
    integral_Ici_eq_integral_Ioi,integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hl]
  simp only [G,div_one]
  ring

theorem price_at_slope (ht : t ≠ 0) :
    price 1 (slope 1 t) (fun _ ↦ t) = -2 * log (slope 1 t)/t := by
  rw [price_formula _ (slope_pos one_pos _) (slope_add_pos one_pos _) ht,one_mul]
  have he := slope_eq one_pos t
  have hu : slope 1 t + t = (slope 1 t)⁻¹ := eq_inv_of_mul_eq_one_right he
  rw [hu,Real.log_inv]
  ring

theorem phi_zero : phi 0 = 2 := by
  rw [phi,peak,price_zero,slope_zero one_pos,Real.sqrt_one]
  norm_num

end
end
end ConductorCutoffs.Profiles
