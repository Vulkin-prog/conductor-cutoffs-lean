module

public import ConductorCutoffs.ProfileDensity

/-! # Admissible tests and the two terms in their cost -/

namespace ConductorCutoffs.Profiles
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Affinity

/-- A perturbation of `z u` on one prime class. -/
structure Weight (z : ℝ) where
  w : Ray → ℝ
  cont : Continuous w
  compact : HasCompactSupport w
  pos : ∀ x, 0 < z * u x + w x

def price (b z : ℝ) (w : Ray → ℝ) := b * ∫ x, 1/(u x * (z*u x + w x)) ∂length

variable {z b e : ℝ} {μ : Measure Ray} {t : Ray → ℝ}

def Weight.normal (W : Weight z) (x : Ray) := z + W.w x / u x

theorem Weight.normal_eq (W : Weight z) (x : Ray) :
    u x * W.normal x = z*u x + W.w x := by
  have := u_pos x
  rw [normal]
  field_simp

theorem Weight.normal_bounds (W : Weight z) : ∃ e : ℝ, 0 < e ∧ Between e W.normal := by
  refine bounded (z := z) (continuous_const.add
    (W.cont.div u_cont fun x ↦ (u_pos x).ne')) ?_ (fun x ↦ ?_)
  · simp only [normal,add_sub_cancel_left,div_eq_mul_inv]
    exact W.compact.mul_right (f' := fun x ↦ (u x)⁻¹)
  · have := W.pos x
    rw [← W.normal_eq] at this
    exact pos_of_mul_pos_right this (u_pos x).le

def toWeight (z : ℝ) (hc : Continuous t) (hk : HasCompactSupport (fun x ↦ t x-z))
    (ht : ∀ x, 0 < t x) : Weight z where
  w x := u x * (t x-z)
  cont := u_cont.mul (hc.sub continuous_const)
  compact := hk.mul_left (f := u)
  pos x := by linarith [mul_pos (u_pos x) (ht x)]

theorem toWeight_normal (hc : Continuous t) (hk : HasCompactSupport (fun x ↦ t x-z))
    (ht : ∀ x, 0 < t x) : (toWeight z hc hk ht).normal = t := by
  funext x
  have := u_pos x
  change z+u x*(t x-z)/u x = t x
  field_simp
  ring

theorem price_normal (b : ℝ) (W : Weight z) :
    price b z W.w = ∫ x, reference b x * (W.normal x)⁻¹ ∂length := by
  rw [price,← integral_const_mul]
  congr 1
  funext x
  rw [← W.normal_eq,reference]
  simp only [sq,mul_assoc,div_eq_mul_inv,mul_inv_rev]
  ring

theorem price_integrable (W : Weight z) :
    Integrable (fun x ↦ 1/(u x * (z*u x + W.w x))) length := by
  obtain ⟨e,he,h⟩ := W.normal_bounds
  have hi : Integrable (fun x ↦ reference 1 x * (W.normal x)⁻¹) length := (reference_finite 1).mul_bdd h.meas.inv.aestronglyMeasurable (ae_of_all _ (h.inv he))
  convert hi using 1
  funext x
  rw [← W.normal_eq,reference]
  simp only [sq,mul_assoc,div_eq_mul_inv,mul_inv_rev]
  ring

theorem cost_eq [IsFiniteMeasure μ] (h : Integrable u μ) (b : ℝ) (W : Weight z) :
    cost length (singular μ) (weighted μ) (reference b) W.normal =
      z * moment μ + price b z W.w + ∫ x, W.w x ∂μ := by
  obtain ⟨e,he,ht⟩ := W.normal_bounds
  have hi := (weighted_density h).finite.mul_bdd ht.meas.aestronglyMeasurable
    (ae_of_all _ (ht.norm he))
  have hj : Integrable (fun x ↦ reference b x * (W.normal x)⁻¹) length := (reference_finite b).mul_bdd ht.meas.inv.aestronglyMeasurable
    (ae_of_all _ (ht.inv he))
  simp only [cost,fee]
  rw [integral_add hi hj,add_right_comm,weighted_integral h ht he,price_normal]
  simp_rw [W.normal_eq]
  rw [integral_add (h.const_mul _) (W.cont.integrable_of_hasCompactSupport W.compact),
    integral_const_mul,moment,add_right_comm]

end
end
end ConductorCutoffs.Profiles
