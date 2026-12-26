module

public import ConductorCutoffs.PolynomialScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Effective size and injectivity on large dyads -/

namespace ConductorCutoffs
open Polynomial Finset Filter

@[expose] public section
noncomputable section

/-- One threshold for positivity, comparability and distinctness. -/
structure FarScale (p : ℝ[X]) (H : ℝ) : Prop where
  toLargeScale : LargeScale p H
  far : 2 * shapeSize p < p.leadingCoeff * H

variable {p : ℝ[X]} {H : ℝ} {k : ℕ}

/-- The shift and size conditions are automatic for large scales. -/
theorem far_eventually (hp : 0 < p.leadingCoeff) :
    ∀ᶠ Y : ℝ in atTop, 2 ≤ Y ∧ FarScale p (Y/2) := by
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_ge_atTop (2 * |shift p|),
    eventually_gt_atTop (4 * shapeSize p / p.leadingCoeff)] with Y h₁ h₂ h₃
  have he := (div_lt_iff₀ hp).mp h₃
  exact ⟨h₁, ⟨by linarith, by linarith⟩, by linarith⟩

theorem FarScale.sep (hh : FarScale p H) (k : ℕ) :
    2 * (shapeSize p * H^k) < p.leadingCoeff * H^(k+1) := by
  have h0 := zero_lt_one.trans_le hh.toLargeScale.1
  rw [pow_succ]
  linarith only [mul_lt_mul_of_pos_right hh.far (pow_pos h0 k)]

theorem FarScale.eval_lower (hh : FarScale p H) (hd : p.natDegree = k + 2)
    (hp : 0 < p.leadingCoeff) {x : ℝ} (hx : OnScale H x) :
    p.leadingCoeff/2 * H^p.natDegree ≤ p.eval x := by
  have h0 := zero_le_one.trans hh.toLargeScale.1
  have he := (abs_le.mp (remainder_bound hd hp hh.toLargeScale hx)).1
  have hm : p.leadingCoeff * H^p.natDegree ≤ mainPower p x :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (center_lower hh.toLargeScale hx) _) hp.le
  have hl := pow_le_pow_right₀ hh.toLargeScale.1 (show k+1 ≤ p.natDegree by omega)
  linarith only [he,hm,hh.sep k,mul_le_mul_of_nonneg_left hl hp.le]

theorem FarScale.injective (hh : FarScale p H) (hd : p.natDegree = k + 2)
    (hp : 0 < p.leadingCoeff) {m n : ℕ} (hm : OnScale H m) (hn : OnScale H n)
    (h : p.eval (m : ℝ) = p.eval (n : ℝ)) : m = n := by
  by_contra hmn
  have h0 := zero_le_one.trans hh.toLargeScale.1
  have hx := center_lower hh.toLargeScale hm
  have hy := center_lower hh.toLargeScale hn
  have hu : 1 ≤ |center p m - center p n| := by
    rw [center,center, add_sub_add_right_eq_sub]
    rcases lt_or_gt_of_ne hmn with he | he
    · rw [abs_sub_comm]
      exact le_trans (le_sub_iff_add_le'.mpr (by exact_mod_cast he : (m:ℝ)+1 ≤ n)) (le_abs_self _)
    · exact le_trans (le_sub_iff_add_le'.mpr (by exact_mod_cast he : (n:ℝ)+1 ≤ m)) (le_abs_self _)
  have hg := power_gap h0 hx hy (k+1)
  rw [show k+1+1 = p.natDegree by omega] at hg
  have hs : p.leadingCoeff * H^(k+1) ≤ |mainPower p m - mainPower p n| := by
    rw [mainPower, mainPower, ← mul_sub, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_right (by positivity) hu).trans hg) hp.le
  have hb := abs_sub_le (mainPower p m) (p.eval (m:ℝ)) (mainPower p n)
  rw [abs_sub_comm (mainPower p m) (p.eval (m:ℝ))] at hb
  have hv := remainder_bound hd hp hh.toLargeScale hn
  rw [← h] at hv
  linarith only [hb,hv,remainder_bound hd hp hh.toLargeScale hm,hs,hh.sep k]

end
end
end ConductorCutoffs
