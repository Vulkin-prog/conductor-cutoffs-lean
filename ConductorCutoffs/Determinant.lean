module

public import ConductorCutoffs.ShiftedPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A bounded determinant for equal quotients on the whole dyad

For a fixed base solution, the shifted determinants have bounded
absolute value. This does not require the solutions to be close.
-/

namespace ConductorCutoffs
open Polynomial

@[expose] public section
noncomputable section

private theorem one_sided_gap {x y H : ℝ} (hh : 0 ≤ H) (hy : H ≤ y)
    (hyx : y ≤ x) (j : ℕ) : H^j * (x-y) ≤ x^(j+1) - y^(j+1) := by
  have hy0 := hh.trans hy
  rw [pow_succ, pow_succ]
  calc
    _ ≤ y^j * (x-y) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh hy _) (sub_nonneg.mpr hyx)
    _ ≤ _ := by
      rw [mul_sub]
      exact sub_le_sub (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy0 hyx _) (hy0.trans hyx)) le_rfl

theorem power_gap {x y H : ℝ} (hh : 0 ≤ H) (hx : H ≤ x) (hy : H ≤ y)
    (j : ℕ) : H^j * |x-y| ≤ |x^(j+1) - y^(j+1)| := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (one_sided_gap hh hy h j).trans (le_abs_self _)
  · rw [abs_sub_comm, abs_sub_comm (x^_), abs_of_nonneg (sub_nonneg.mpr h)]
    exact (one_sided_gap hh hx h j).trans (le_abs_self _)

variable {p : ℝ[X]} {k : ℕ} {H x y u v : ℝ}

theorem mainPower_bound (hd : p.natDegree = k+2) (hp : 0 < p.leadingCoeff)
    (hh : LargeScale p H) (hx : OnScale H x) :
    |mainPower p x| ≤ 2 * shapeSize p * H^p.natDegree := by
  have hl := pow_le_pow_right₀ hh.1 (show k ≤ p.natDegree by omega)
  have hc := zero_le_one.trans (shapeSize_one p)
  calc
    _ = |p.eval x - (p.eval x - mainPower p x)| := by rw [sub_sub_cancel]
    _ ≤ _ := by
      refine (abs_sub _ _).trans ?_
      linarith only [eval_bound hh hx, remainder_bound hd hp hh hx,
        mul_le_mul_of_nonneg_left hl hc]

theorem product_error (hd : p.natDegree = k+2) (hp : 0 < p.leadingCoeff)
    (hh : LargeScale p H) (hx : OnScale H x) (hy : OnScale H y) :
    |p.eval x * p.eval y - p.leadingCoeff^2 * (center p x * center p y)^p.natDegree|
      ≤ 3 * shapeSize p ^ 2 * (H^2)^(k+1) := by
  have h0 := zero_le_one.trans hh.1
  have hc := zero_le_one.trans (shapeSize_one p)
  calc
    _ = |(p.eval x - mainPower p x) * p.eval y +
        mainPower p x * (p.eval y - mainPower p y)| := by
      rw [mul_pow]
      unfold mainPower
      congr 1
      ring
    _ ≤ _ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      refine (add_le_add (mul_le_mul (remainder_bound hd hp hh hx) (eval_bound hh hy)
        (abs_nonneg _) (by positivity)) (mul_le_mul (mainPower_bound hd hp hh hx)
        (remainder_bound hd hp hh hy) (abs_nonneg _) (by positivity))).trans ?_
      rw [hd]
      apply le_of_eq
      ring

def detLimit (p : ℝ[X]) := 6 * shapeSize p ^ 2 / p.leadingCoeff^2

/-- Equal quotients force bounded shifted cross difference. -/
theorem determinant_bound (hd : p.natDegree = k+2) (hp : 0 < p.leadingCoeff)
    (hh : LargeScale p H) (hx : OnScale H x) (hy : OnScale H y)
    (hu : OnScale H u) (hv : OnScale H v)
    (he : p.eval x * p.eval v = p.eval u * p.eval y) :
    |center p x * center p v - center p u * center p y| ≤ detLimit p := by
  have h0 := lt_of_lt_of_le zero_lt_one hh.1
  have hpow (z t : ℝ) (hz : OnScale H z) (ht : OnScale H t) :
      H^2 ≤ center p z * center p t := by
    rw [sq]
    exact mul_le_mul (center_lower hh hz) (center_lower hh ht) h0.le
      (h0.le.trans (center_lower hh hz))
  have hg := power_gap (sq_nonneg _) (hpow x v hx hv) (hpow u y hu hy) (k+1)
  rw [show k+1+1 = p.natDegree by omega] at hg
  rw [detLimit, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (H^2)^(k+1) by positivity)
  have ha := product_error hd hp hh hx hv
  have hb := product_error hd hp hh hu hy
  rw [he] at ha
  have hdif := abs_sub_le (p.leadingCoeff^2 * (center p x * center p v)^p.natDegree)
    (p.eval u * p.eval y) (p.leadingCoeff^2 * (center p u * center p y)^p.natDegree)
  rw [abs_sub_comm (p.leadingCoeff^2 * _) (p.eval u * p.eval y), ← mul_sub, abs_mul, abs_of_nonneg
    (sq_nonneg _)] at hdif
  linarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg p.leadingCoeff), ha, hb, hdif]

end
end
end ConductorCutoffs
