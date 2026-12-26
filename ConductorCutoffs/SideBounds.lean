module

public import ConductorCutoffs.DivisorWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The three costs of a pair box -/

namespace ConductorCutoffs
open Real Finset

@[expose] public section
noncomputable section

variable {K : ℝ} {a b A B : ℕ} {p q : ℕ × ℕ}

theorem side_le (hk : 0 ≤ K) (ha : 0 < a) (hb : 0 < b) :
    side K a b ≤ K * (√(a : ℝ))⁻¹ * (√(b : ℝ))⁻¹ := by
  let m := max a b
  have hm := Nat.cast_le (α := ℝ) |>.mpr (show a ≤ m from le_max_left _ _)
  have hn := Nat.cast_le (α := ℝ) |>.mpr (show b ≤ m from le_max_right _ _)
  have hl : √(a : ℝ) * √(b : ℝ) ≤ m := by
    rw [← sqrt_mul (by positivity), sqrt_le_iff]
    exact ⟨Nat.cast_nonneg _, (mul_le_mul hm hn (by positivity) (Nat.cast_nonneg _)).trans_eq
      (sq _).symm⟩
  rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hk (by positivity) hl

theorem side_product_le (hk : 0 ≤ K) (hp : p ∈ factors K A) (hq : q ∈ factors K B) :
    side K p.1 q.1 * side K p.2 q.2 ≤ K ^ 2 / (√(A : ℝ) * √(B : ℝ)) := by
  obtain ⟨ha,hc⟩ := factors_pos hp
  obtain ⟨hb,hd⟩ := factors_pos hq
  have p1 := side_le hk ha hb
  have p2 := side_le hk hc hd
  refine (mul_le_mul p1 p2 (side_nonneg hk _ _) (by positivity)).trans_eq ?_
  rw [← (mem_factors.mp hp).1.1, ← (mem_factors.mp hq).1.1, Nat.cast_mul, Nat.cast_mul,
    sqrt_mul (by positivity), sqrt_mul (by positivity)]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Separable factor contributed by each box to the nonlinear term. -/
def boxTail (K : ℝ) (A B : ℕ) :=
  K ^ (3 / 2 : ℝ) / ((A : ℝ) ^ (3 / 8 : ℝ) * (B : ℝ) ^ (3 / 8 : ℝ))

theorem boxTail_nonneg (hk : 0 ≤ K) (A B : ℕ) : 0 ≤ boxTail K A B := by
  unfold boxTail
  positivity

theorem nonlinear_le (hk : 0 ≤ K) (hp : p ∈ factors K A) (hq : q ∈ factors K B) :
    (side K p.1 q.1 * side K p.2 q.2) ^ (3/4 : ℝ) ≤ boxTail K A B := by
  refine (rpow_le_rpow (mul_nonneg (side_nonneg hk _ _) (side_nonneg hk _ _))
    (side_product_le hk hp hq) (by norm_num : (0 : ℝ) ≤ 3/4)).trans_eq ?_
  rw [div_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
    ← rpow_natCast_mul hk, sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul (Nat.cast_nonneg _),
    ← rpow_mul (Nat.cast_nonneg _)]
  norm_num [boxTail]

theorem sum_horizontal (hk : 0 ≤ K) (A B : ℕ) :
    ∑ p ∈ factors K A, ∑ q ∈ factors K B, side K p.1 q.1 ≤
      K * shortWeight K A * shortWeight K B := by
  unfold shortWeight
  rw [mul_sum (factors K A), sum_mul]
  refine sum_le_sum fun p hp ↦ ?_
  rw [mul_sum]
  exact sum_le_sum fun q hq ↦ side_le hk (factors_pos hp).1 (factors_pos hq).1

theorem sum_vertical (hk : 0 ≤ K) (A B : ℕ) :
    ∑ p ∈ factors K A, ∑ q ∈ factors K B, side K p.2 q.2 ≤
      K * shortWeight K A * shortWeight K B := by
  rw [← shortWeight_swap, ← shortWeight_swap K B, mul_sum (factors K A), sum_mul]
  refine sum_le_sum fun p hp ↦ ?_
  rw [mul_sum]
  exact sum_le_sum fun q hq ↦ side_le hk (factors_pos hp).2 (factors_pos hq).2

theorem sum_nonlinear (hk : 0 ≤ K) (A B : ℕ) :
    ∑ p ∈ factors K A, ∑ q ∈ factors K B, (side K p.1 q.1 * side K p.2 q.2) ^ (3/4 : ℝ) ≤
      K ^ (3/2 : ℝ) * tailWeight A * tailWeight B := by
  refine le_trans (sum_le_sum fun p hp ↦ sum_le_sum fun q hq ↦ nonlinear_le hk hp hq) ?_
  simp only [sum_const, nsmul_eq_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (factors_count _ _) (factors_count _ _)
    (Nat.cast_nonneg _) (divisorCount_nonneg _)) (boxTail_nonneg hk _ _)).trans_eq ?_
  unfold tailWeight boxTail
  simp only [div_eq_mul_inv, mul_inv]
  ring

end
end
end ConductorCutoffs
