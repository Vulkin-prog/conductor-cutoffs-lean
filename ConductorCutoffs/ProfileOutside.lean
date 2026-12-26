module

public import ConductorCutoffs.ProfileTrial
public import ConductorCutoffs.ProfileMoment

/-! # Blowing down the objective outside the moment constraint -/

namespace ConductorCutoffs.Profiles
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {z : ℝ} {ν : Profile ι} {b : ι → ℝ}

theorem tilt_lower (hz : 1 ≤ z) (n : ℕ) (x : Ray) :
    u x ≤ z*u x + (1-z)*trunc n x := by
  linarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr (trunc_le n x))]

def tilt (hz : 1 ≤ z) (n : ℕ) : Weight z where
  w x := (1-z) * trunc n x
  cont := continuous_const.mul (trunc_cont n)
  compact := (trunc_compact n).mul_left (f := fun _ ↦ 1-z)
  pos x := (u_pos x).trans_le (tilt_lower hz n x)

theorem tilt_price (hz : 1 ≤ z) (n : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    price d z (tilt hz n).w ≤ d := by
  have H : (∫ x, 1/(u x*(z*u x+(tilt hz n).w x)) ∂length) ≤ 1 := by
    refine le_trans (integral_mono (price_integrable (tilt hz n)) (reference_finite 1)
      fun x ↦ ?_) (reference_mass _).le
    rw [reference,sq]
    exact one_div_le_one_div_of_le (mul_pos (u_pos x) (u_pos x))
      (mul_le_mul_of_nonneg_left (tilt_lower hz n x) (u_pos x).le)
  exact mul_le_of_le_one_right hd H

/-- The same compact truncation works for all large slopes and all classes,
including profiles whose first moment is infinite. -/
theorem objective_outside (hb : ∀ j, 0 ≤ b j) (h : ¬ InBudget ν) (R : ℝ) :
    ∃ W : Trial ι, objective b ν W ≤ R := by
  rw [inBudget_iff,not_forall] at h
  obtain ⟨n,hn⟩ := h
  let S := truncated n ν
  let B := ∑ j, b j
  have hS : 0 < S-1 := sub_pos.mpr (lt_of_not_ge hn)
  let z := max 1 ((B+S-R)/(S-1))
  have hz : 1 ≤ z := le_max_left ..
  let W : Trial ι := ⟨z,one_pos.trans_le hz,fun _ ↦ tilt hz n⟩
  have hI : I b W ≤ B := Finset.sum_le_sum fun j _ ↦ tilt_price hz n (hb j)
  have he : pairing ν W = (1-z)*S := by
    simp only [pairing,W,tilt,integral_const_mul,S,truncated,Finset.mul_sum]
  have hu : B+S-R ≤ z*(S-1) := (div_le_iff₀ hS).mp (le_max_right ..)
  refine ⟨W,?_⟩
  rw [objective,he]
  change z+I b W+(1-z)*S ≤ R
  linarith

end
end
end ConductorCutoffs.Profiles
