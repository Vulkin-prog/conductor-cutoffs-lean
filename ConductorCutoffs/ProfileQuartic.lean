module

public import ConductorCutoffs.ProfilePath

/-! # A global quartic enclosure and an explicit sixth-order remainder -/

namespace ConductorCutoffs.Profiles
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {x d a : ℝ}

/-- The coefficient of the leading error at the centre already gives a
one-sided bound on the entire admissible mass interval. -/
theorem Path.lower_error (H : Path x d a) : 81/20*d^4 ≤ 2-3*d^2-2*a := by
  have hx := H.pos
  have hp : 0 < 1-x^2 := by nlinarith [H.lt]
  have hd : 0 ≤ d := by linarith [H.range.1]
  have h1 : 0 ≤ 2*x^3/15-x^5/60 := by
    linarith [show 0 ≤ x^3*(1-x^2) by positivity,show 0 ≤ x^3 by positivity]
  have h2 : 0 ≤ 4*x/3-x^3/6 := by linarith [mul_pos hx hp]
  have ht := mul_le_mul (show 2*x^3/15-x^5/60 ≤ 2*x/3-d by linarith [H.upper])
    (show 4*x/3-x^3/6 ≤ 2*x/3+d by linarith [H.interval.1])
    h2 (by linarith [H.range.2])
  have he : d^4 ≤ (2*x/3)^3*(2*x/3-7*x^3/60) := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ hd H.range.2 _) H.interval.2 hd (by positivity)
  linarith [H.hi,show 0 ≤ x^6 by positivity,show 0 ≤ x^8 by positivity]

theorem Path.upper_error (H : Path x d a) : 2-3*d^2-2*a ≤ 20*d^4 := by
  have hx := H.pos
  have hp : 0 < 1-x^2 := by nlinarith [H.lt]
  have hd : 0 ≤ 2*x/3-x^3/6 := by linarith [mul_pos hx hp]
  have h1 := pow_le_pow_left₀ hd H.interval.1 2
  have h2 := mul_le_mul_of_nonneg_left H.interval.1 hx.le
  have h3 : x^4/16+x^4*(1-x^2)/12 ≤ d^4 := by
    have hu : x^2/4+x^2*(1-x^2)/6 ≤ d^2 := by linarith [sq_nonneg (d-x/2)]
    linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg x),sq_nonneg (d^2-x^2/4)]
  linarith [H.lo,show 0 ≤ x^4*(1-x^2) by positivity]

theorem Path.remainder (H : Path x d a) :
    2-3*d^2-2*a ≤ 81/20*d^4 + 256/3*d^6 := by
  have hx := H.pos
  have hd : 0 ≤ d := by linarith [H.range.1]
  have ht := mul_le_mul (show 2*x/3-d ≤ 2*x^3/15+x^5/30 by linarith [H.lower])
    (show 2*x/3+d ≤ 4*x/3 by linarith [H.range.2]) (by positivity) (by positivity)
  have he := mul_le_mul_of_nonneg_left H.interval.1 (show 0 ≤ x^3 by positivity)
  have h4 : 0 ≤ (d-2*x/3)^2*(d^2+4*x*d/3+4*x^2/3) := by positivity
  have h6 := pow_le_pow_left₀ (by positivity : 0 ≤ x/2) H.range.1 6
  linarith [H.lo]

/-- Uniform on both sides of the central mass. -/
theorem error_at_tilt (t : ℝ) :
    let d := h t - 1/2
    81/20*d^4 ≤ 2-3*d^2-2*intensity t ∧
    2-3*d^2-2*intensity t ≤ 20*d^4 ∧
    2-3*d^2-2*intensity t ≤ 81/20*d^4 + 256/3*d^6 := by
  have main (s : ℝ) (hs : 0 < s) :
      ∃ x, Path x (1/2-h s) (intensity s) := path_of_pos hs
  dsimp only
  rcases lt_trichotomy t 0 with ht|ht|ht
  · obtain ⟨x,H⟩ := main (-t) (by linarith)
    rw [h_neg,intensity_neg,show 1/2-(1-h t) = h t-1/2 by ring] at H
    exact ⟨H.lower_error,H.upper_error,H.remainder⟩
  · rw [ht,h_zero,intensity_eq,slope_zero one_pos,Real.sqrt_one]
    norm_num
  · obtain ⟨x,H⟩ := main t ht
    rw [show h t-1/2 = -(1/2-h t) by ring,neg_sq,
      show (-(1/2-h t))^4 = (1/2-h t)^4 by ring,
      show (-(1/2-h t))^6 = (1/2-h t)^6 by ring]
    exact ⟨H.lower_error,H.upper_error,H.remainder⟩

end
end
end ConductorCutoffs.Profiles
