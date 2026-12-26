module

public import ConductorCutoffs.EulerPowers
public import ConductorCutoffs.PrimeScales

/-! # The logarithmic auxiliary tilt on small and large prime factors -/

namespace ConductorCutoffs.Euler
open Finset Filter Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Primes

def Z (n : ℕ) := extend (fun p ↦ L (3*p)) n

variable {p n : ℕ} {x y A : ℝ}

theorem L_mono (hx : 0 < x) (hxy : x ≤ y) : L x ≤ L y :=
  sqrt_le_sqrt (sqrt_le_sqrt (log_le_log hx hxy))

theorem log_three (hx : 3 ≤ x) : 1 ≤ log x :=
  (le_log_iff_exp_le (by linarith)).mpr (by linarith [exp_one_lt_d9])

theorem L_ge (hx : 3 ≤ x) : 1 ≤ L x := by
  have H := sqrt_le_sqrt (sqrt_le_sqrt (log_three hx))
  simpa only [L,sqrt_one] using H

theorem Z_prime (hp : p.Prime) : Z p = L (3*p) := extend_prime _ hp

theorem Z_ge (p : ℕ) (hp : p.Prime) : 1 ≤ Z p := by
  have hv : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
  rw [Z_prime hp]
  exact L_ge (by linarith)

theorem Z_tilt : Tilt Z :=
  extend_tilt fun p hp ↦ (Z_prime hp) ▸ zero_lt_one.trans_le (Z_ge p hp)

theorem Z_local (hp : p.Prime) : Z p = log (3*p) ^ (1/4:ℝ) := by
  have hv : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
  have h := log_nonneg (by linarith : 1 ≤ 3*(p:ℝ))
  rw [Z_prime hp,L,sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul h,
    show (1/2:ℝ)*(1/2) = 1/4 by norm_num]

theorem L_three (hy : 3 ≤ y) : L (3*y) ≤ 2*L y := by
  have hp : 1 < y := by linarith
  have hh : 1 < 3*y := by linarith
  have he : log (3*y) ≤ 16*log y := by
    rw [log_mul (by norm_num) (by linarith)]
    linarith [log_le_log (by norm_num : (0:ℝ) < 3) hy,log_pos hp]
  rw [← sq_le_sq₀ (L_pos hh).le (mul_pos (by norm_num) (L_pos hp)).le,
    ← sq_le_sq₀ (sq_nonneg _) (sq_nonneg _),← pow_mul,← pow_mul,mul_pow]
  norm_num only [show (2:ℕ)*2 = 4 by rfl,L_four hp,L_four hh]
  linarith

theorem L_decrease (hx : 3 ≤ x) (hxy : x ≤ y) :
    L y / √y ≤ L x / √x := by
  have h1 : 1 < x := by linarith
  have h2 := h1.trans_le hxy
  have hp := zero_lt_one.trans h1
  have hq := zero_lt_one.trans h2
  have hu := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne'] at hu
  have hv : 1 ≤ y/x := (one_le_div hp).mpr hxy
  have hl : log y ≤ (y/x)^2 * log x := by
    have hr : y/x ≤ (y/x)^2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr (log_three hx)) (sub_nonneg.mpr (hv.trans hr))]
  have hh : log y * x^2 ≤ y^2 * log x := by
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hl
    exact hl
  have hL := L_pos h2
  have hR := L_pos h1
  rw [div_le_div_iff₀ (by positivity) (by positivity),
    ← sq_le_sq₀ (by positivity) (by positivity),← sq_le_sq₀ (sq_nonneg _) (sq_nonneg _),
    mul_pow (L y),mul_pow (L x),sq_sqrt hp.le,sq_sqrt hq.le,mul_pow,mul_pow,← pow_mul,← pow_mul]
  change L y ^ 4 * x^2 ≤ L x ^ 4 * y^2
  rw [L_four h1,L_four h2,mul_comm (log x)]
  exact hh

theorem Z_small (hy : 3 ≤ y) (hp : p.Prime) (hl : (p:ℝ) ≤ y) : Z p ≤ 2*L y := by
  have hv : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [Z_prime hp]
  exact (L_mono (by positivity) (by linarith : 3*(p:ℝ) ≤ 3*y)).trans (L_three hy)

theorem Z_large (hy : 3 ≤ y) (hp : p.Prime) (hl : y ≤ p) :
    Z p / √(p:ℝ) ≤ 2*L y/√y := by
  have hx : 0 < y := by linarith
  have hv := hx.trans_le hl
  rw [Z_prime hp]
  calc
    _ ≤ 2*L p/√(p:ℝ) :=
      div_le_div_of_nonneg_right (L_three (hy.trans hl)) (sqrt_nonneg _)
    _ ≤ _ := by
      rw [mul_div_assoc,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (L_decrease hy hl) (by norm_num)

end
end
end ConductorCutoffs.Euler
