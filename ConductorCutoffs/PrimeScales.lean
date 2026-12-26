module

public import ConductorCutoffs.PrimeRoot

/-! # The three scales in the transition regime -/

namespace ConductorCutoffs.Primes
open MeasureTheory Real Filter Finset
open scoped ENNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

/-- In this section the limit variable y is log V. -/
def S (y : ℝ) := √(y/log y)
def H (y : ℝ) := √(y*log y)
def L (y : ℝ) := √(√(log y))

variable {y : ℝ}

theorem S_pos (hy : 1 < y) : 0 < S y := sqrt_pos_of_pos
  (div_pos (zero_lt_one.trans hy) (log_pos hy))

theorem H_pos (hy : 1 < y) : 0 < H y := sqrt_pos_of_pos
  (mul_pos (zero_lt_one.trans hy) (log_pos hy))

theorem L_pos (hy : 1 < y) : 0 < L y := sqrt_pos_of_pos (sqrt_pos_of_pos (log_pos hy))

theorem S_sq (hy : 1 < y) : S y ^ 2 = y/log y :=
  sq_sqrt (div_pos (zero_lt_one.trans hy) (log_pos hy)).le

theorem H_sq (hy : 1 < y) : H y ^ 2 = y*log y :=
  sq_sqrt (mul_pos (zero_lt_one.trans hy) (log_pos hy)).le

theorem L_sq (hy : 1 < y) : L y ^ 2 = √(log y) :=
  sq_sqrt (sqrt_pos_of_pos (log_pos hy)).le

theorem L_four (hy : 1 < y) : L y ^ 4 = log y := by
  rw [show (4:ℕ) = 2*2 by rfl,pow_mul,L_sq hy,sq_sqrt (log_pos hy).le]

theorem S_eq (hy : 1 < y) : S y = √y / √(log y) :=
  sqrt_div (zero_lt_one.trans hy).le _

theorem SH (hy : 1 < y) : S y * H y = y := by
  have hp := zero_lt_one.trans hy
  have hl := log_pos hy
  rw [S,H,← sqrt_mul (by positivity),show y/log y*(y*log y) = y^2 by field_simp,sqrt_sq hp.le]

theorem H_eq (hy : 1 < y) : H y = S y * log y := by
  apply mul_left_cancel₀ (S_pos hy).ne'
  rw [SH hy,← mul_assoc,← sq,S_sq hy,div_mul_cancel₀ _ (log_pos hy).ne']

theorem small_eq (hy : 1 < y) : √y / log y = S y / L y ^ 2 := by
  rw [S_eq hy,L_sq hy,div_div,mul_self_sqrt (log_pos hy).le]

theorem S_top : Tendsto S atTop atTop := by
  have h : Tendsto (fun y : ℝ ↦ log y/y) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h' : Tendsto (fun y : ℝ ↦ log y/y) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h,?_⟩
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_pos (log_pos hx) (zero_lt_one.trans hx)
  have he : Tendsto (fun y : ℝ ↦ y/log y) atTop atTop := by
    simpa only [Function.comp_def,inv_div] using tendsto_inv_nhdsGT_zero.comp h'
  exact tendsto_sqrt_atTop.comp he

theorem H_top : Tendsto H atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ S_top
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1] with x hl hx
  rw [H_eq hx]
  exact le_mul_of_one_le_right (S_pos hx).le hl

theorem L_top : Tendsto L atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp tendsto_log_atTop)

theorem log_div_S : Tendsto (fun y ↦ log y / S y) atTop (𝓝 0) := by
  have h : Tendsto (fun y : ℝ ↦ (log y)^3 / y) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
  refine (show Tendsto (fun y ↦ √((log y)^3/y)) atTop (𝓝 0) from
    by simpa using h.sqrt).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with y hy
  have hp := zero_lt_one.trans hy
  have hl := log_pos hy
  have hs := S_pos hy
  rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity),div_pow,S_sq hy]
  field_simp

theorem small_div_S : Tendsto (fun y ↦ (√y / log y) / S y) atTop (𝓝 0) := by
  refine (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop
    (tendsto_sqrt_atTop.comp tendsto_log_atTop)).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with y hy
  have hl := log_pos hy
  have hs := S_pos hy
  rw [small_eq hy,L_sq hy,Function.comp_apply]
  field_simp

end
end
end ConductorCutoffs.Primes
