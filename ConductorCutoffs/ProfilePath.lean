module

public import ConductorCutoffs.ProfileLog

/-! # Rational control of the entropy and mass in a bounded parameter -/

namespace ConductorCutoffs.Profiles
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

/-- The parameter `x = (1-λ)/(1+λ)` stays in (0,1) for every positive tilt. -/
structure Path (x d a : ℝ) : Prop where
  pos : 0 < x
  lt : x < 1
  lo : 1 - 2*x^2/3 - 2*x^4/15 - x^6/5 ≤ a
  hi : a ≤ 1 - 2*x^2/3 - 2*x^4/15
  link : 4*x*d = 1 + x^2 - (1-x^2)*a

theorem path_of_pos {t : ℝ} (ht : 0 < t) :
    ∃ x, Path x (1/2-h t) (intensity t) := by
  obtain ⟨x,hx,hu,hz,he⟩ := parameter_pos ht
  have hp : 0 < 1-x^2 := by nlinarith
  have hl : intensity t * x = (1-x^2)*halfLog x := by
    have hh : intensity t*t = 4*halfLog x := by
      rw [intensity,price_at_slope ht.ne',div_mul_cancel₀ _ ht.ne',hz,halfLog,
        ← inv_div (1+x) (1-x),Real.log_inv]
      ring
    linarith [congrArg (fun r : ℝ ↦ r*intensity t) he,congrArg (fun r : ℝ ↦ r*(1-x^2)) hh]
  refine ⟨x,hx,hu,?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hx
    linarith [mul_le_mul_of_nonneg_left (log_lower hx.le hu) hp.le]
  · have H := mul_le_mul_of_nonneg_left (log_upper hx.le hu) hp.le
    have hh : (1-x^2)*(x^5/(5*(1-x^2))) = x^5/5 := by field_simp
    rw [mul_add _ (x+x^3/3),hh] at H
    apply le_of_mul_le_mul_right _ hx
    linarith
  · have hh : (1-x^2)*slope 1 t = (1-x)^2 := by
      rw [hz,show 1-x^2 = (1-x)*(1+x) by ring]
      field_simp
    rw [intensity_eq]
    linarith [congrArg (fun r : ℝ ↦ r*h t) he]

variable {x d a : ℝ}

theorem Path.lower (H : Path x d a) : 2*x/3 - 2*x^3/15 - x^5/30 ≤ d := by
  apply le_of_mul_le_mul_left _ H.pos
  have hp : 0 < 1-x^2 := by nlinarith [H.pos,H.lt]
  linarith [H.link,mul_le_mul_of_nonneg_left H.hi hp.le]

theorem Path.upper (H : Path x d a) : d ≤ 2*x/3 - 2*x^3/15 + x^5/60 := by
  apply le_of_mul_le_mul_left _ H.pos
  have hp : 0 < 1-x^2 := by nlinarith [H.pos,H.lt]
  have hx := H.pos
  linarith [H.link,mul_le_mul_of_nonneg_left H.lo hp.le,show 0 ≤ x^8 by positivity]

theorem Path.interval (H : Path x d a) :
    2*x/3 - x^3/6 ≤ d ∧ d ≤ 2*x/3 - 7*x^3/60 := by
  have hx := H.pos
  have hp : 0 < 1-x^2 := by nlinarith [H.lt]
  have hs : 0 ≤ x^3*(1-x^2) := by positivity
  constructor <;> linarith [H.lower,H.upper]

theorem Path.range (H : Path x d a) : x/2 ≤ d ∧ d ≤ 2*x/3 := by
  have hx := H.pos
  have hp : 0 < 1-x^2 := by nlinarith [H.lt]
  constructor <;> linarith [H.interval.1,H.interval.2,mul_pos hx hp,show 0 < x^3 by positivity]

end
end
end ConductorCutoffs.Profiles
