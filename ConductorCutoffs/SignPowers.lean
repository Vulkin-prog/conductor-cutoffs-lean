module

public import ConductorCutoffs.SignExpectation

/-! # A two-point estimate for all even centered moments -/

namespace ConductorCutoffs.Cube
open Real Finset Filter
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {s t x z : Finset ℕ} {u v : ℕ → ℝ} {i j r : ℕ}
variable {α β : Type*}

theorem pow_distance (x y : ℝ) (r : ℕ) :
    |y^(2*r+1) - x^(2*r+1)| ≤
      ((2*r+1:ℕ):ℝ) * (y^(2*r) + x^(2*r)) * |y-x| := by
  let z := max |x| |y|
  have h₀ : 0 ≤ z := le_trans (abs_nonneg _) (le_max_left ..)
  have he (v : ℝ) : |v|^(2*r) = v^(2*r) := by rw [pow_mul,sq_abs,pow_mul]
  have hz : z^(2*r) ≤ y^(2*r)+x^(2*r) := by
    unfold z
    rcases le_total |x| |y| with h|h
    · rw [max_eq_right h,he]
      exact le_add_of_nonneg_right (by rw [pow_mul]; positivity)
    rw [max_eq_left h,he]
    exact le_add_of_nonneg_left (by rw [pow_mul]; positivity)
  rw [← geom_sum₂_mul,abs_mul]
  refine mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs ..).trans ?_) (abs_nonneg _)
  refine (sum_le_sum (g := fun _ ↦ y^(2*r)+x^(2*r)) ?_).trans_eq (by
    rw [sum_const,card_range,nsmul_eq_mul])
  intro i hi
  rw [abs_mul,abs_pow,abs_pow]
  have hh := mem_range.mp hi
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg y) (le_max_right |x| |y|) i)
    (pow_le_pow_left₀ (abs_nonneg x) (le_max_left |x| |y|) _) (by positivity)
    (by change 0 ≤ z^i;positivity)).trans ?_
  rw [← pow_add,show i+(2*r+1-1-i) = 2*r by omega]
  exact hz

theorem two_point {p u a x y : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hu : p = (1+u)/2)
    (ha : y-x = 2*a) (r : ℕ) :
    (1-p)*(a*(-1-u)*x^(2*r+1)) + p*(a*(1-u)*y^(2*r+1)) ≤
      ((4:ℝ)*((2*r+1:ℕ):ℝ)*a^2)*((1-p)*x^(2*r) + p*y^(2*r)) := by
  have hp₀ := hp.1
  have hp' := sub_nonneg.mpr hp.2
  have hx : 0 ≤ x^(2*r) := by rw [pow_mul];positivity
  have hy : 0 ≤ y^(2*r) := by rw [pow_mul];positivity
  have hh : p*(1-p)*(y^(2*r)+x^(2*r)) ≤ (1-p)*x^(2*r) + p*y^(2*r) := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hp' hp.2) hx
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp₀ (show 1-p ≤ 1 by linarith)) hy
    linarith
  calc
    _ = 2*p*(1-p) * (a*(y^(2*r+1)-x^(2*r+1))) := by rw [hu];ring
    _ ≤ 2*p*(1-p) * (|a| *(((2*r+1:ℕ):ℝ)*(y^(2*r)+x^(2*r))*|y-x|)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (pow_distance ..) (abs_nonneg _)
    _ = ((4:ℝ)*((2*r+1:ℕ):ℝ)*a^2)*(p*(1-p)*(y^(2*r)+x^(2*r))) := by
      rw [ha,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),← sq_abs a]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

end
end
end ConductorCutoffs.Cube
