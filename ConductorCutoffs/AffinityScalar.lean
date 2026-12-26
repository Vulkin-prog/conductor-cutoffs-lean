module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-! # Positive test functions in the variational formula for affinity -/

namespace ConductorCutoffs.Affinity
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

/-- Clipped without a case split at either boundary. -/
def smoothRatio (ε a b : ℝ) :=
  if √a + √b = 0 then 1 else (√b + ε * √a) / (√a + ε * √b)

def fee (a b t : ℝ) := a*t + b*t⁻¹

variable {a b ε t r : ℝ}

theorem lower (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    2 * √a * √b ≤ fee a b t := by
  rw [fee,← div_eq_mul_inv,← sub_le_iff_le_add',le_div_iff₀ ht]
  have h1 : (√a*t)^2 = a*t^2 := by rw [mul_pow,sq_sqrt ha]
  nlinarith [sq_sqrt hb,sq_nonneg (√a*t-√b)]

theorem upper (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 < ε) (he' : ε ≤ 1) :
    ε ≤ smoothRatio ε a b ∧ smoothRatio ε a b ≤ 1/ε ∧
    fee a b (smoothRatio ε a b) ≤ 2 * √a * √b + ε*(a+b) := by
  unfold smoothRatio
  split
  next hz =>
    have ha' : √a = 0 := by linarith [sqrt_nonneg a,sqrt_nonneg b]
    have hb' : √b = 0 := by linarith
    have hu := sq_sqrt ha
    have hv := sq_sqrt hb
    rw [ha'] at hu
    rw [hb'] at hv
    have : a = 0 := by linarith
    have : b = 0 := by linarith
    subst a b
    exact ⟨he',(one_le_div he).mpr he',by simp [fee]⟩
  next hz =>
    have hx : 0 < √a + √b := lt_of_le_of_ne (by positivity) (Ne.symm hz)
    have h1 : 0 < √a + ε * √b := by
      nlinarith [sqrt_nonneg a,sqrt_nonneg b,mul_pos he hx]
    have h2 : 0 < √b + ε * √a := by
      nlinarith [sqrt_nonneg a,sqrt_nonneg b,mul_pos he hx]
    have hh : ε^2 ≤ 1 := pow_le_one₀ he.le he'
    refine ⟨(le_div_iff₀ h1).mpr ?_,(div_le_div_iff₀ h1 he).mpr ?_,?_⟩
    · nlinarith [mul_le_mul_of_nonneg_right hh (sqrt_nonneg b)]
    · nlinarith [mul_le_mul_of_nonneg_right hh (sqrt_nonneg a)]
    have hl : a * ((√b+ε*√a)/(√a+ε*√b)) ≤ √a * √b + ε*a := by
      rw [← mul_div_assoc,div_le_iff₀ h1]
      have ht : a * √b = √a * √b * √a := by rw [mul_right_comm,← sq,sq_sqrt ha]
      nlinarith [mul_nonneg (by positivity : 0 ≤ √a*√b + ε*a) (by positivity : 0 ≤ ε*√b)]
    have hr : b * ((√a+ε*√b)/(√b+ε*√a)) ≤ √a * √b + ε*b := by
      rw [← mul_div_assoc,div_le_iff₀ h2]
      have ht : b * √a = √a * √b * √b := by rw [mul_assoc,← sq,sq_sqrt hb,mul_comm]
      nlinarith [mul_nonneg (by positivity : 0 ≤ √a*√b + ε*b) (by positivity : 0 ≤ ε*√a)]
    rw [fee,inv_div]
    linarith

theorem perturb (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 < ε) (he' : ε ≤ 1)
    (ht : ε ≤ t) (hr : ε ≤ r) :
    fee a b r ≤ fee a b t + (ε^2)⁻¹ * ((a+b)*|r-t|) := by
  have hp := he.trans_le ht
  have hq := he.trans_le hr
  have hu : 1 ≤ (ε^2)⁻¹ := one_le_inv₀ (by positivity) |>.mpr (pow_le_one₀ he.le he')
  have h1 : r-t ≤ (ε^2)⁻¹ * |r-t| :=
    (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) hu)
  have h2 : r⁻¹-t⁻¹ ≤ (ε^2)⁻¹ * |r-t| := by
    rw [inv_sub_inv hq.ne' hp.ne',mul_comm _ |r-t|,← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right ((le_abs_self (t-r)).trans_eq (abs_sub_comm _ _)) (by positivity : 0 ≤ r*t)).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by rw [sq]; gcongr))
  rw [fee,fee]
  linarith [mul_le_mul_of_nonneg_left h1 ha,mul_le_mul_of_nonneg_left h2 hb]

end
end
end ConductorCutoffs.Affinity
