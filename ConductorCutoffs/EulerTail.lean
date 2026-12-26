module

public import ConductorCutoffs.EulerExtension

/-! # Separating the linear term in the local sums -/

namespace ConductorCutoffs.Euler
open Finset Filter Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

/-- Polynomial majorant with exact difference at ratio 3/4. -/
def poly (n : ℕ) := 8*((n:ℝ)+1)^2 + 48*((n:ℝ)+1) + 168

theorem poly_pos (n : ℕ) : 0 < poly n := by unfold poly; positivity

theorem poly_eq (n : ℕ) : 2*((n:ℝ)+1)^2 + 3/4*poly (n+1) = poly n := by
  unfold poly
  push_cast
  ring

variable {r C : ℝ} {a : ℕ → ℝ} {k : ℕ}

theorem poly_tail (hr : 0 ≤ r) (hr' : r ≤ 3/4) (ha : ∀ i, 2 ≤ i → a i ≤ 2*((i:ℝ)+1)^2*r^i)
    (n : ℕ) (hn : 2 ≤ n) (m : ℕ) : ∑ i ∈ range m, a (n+i) ≤ poly n*r^n := by
  induction m generalizing n with
  | zero =>
    rw [sum_range_zero]
    exact mul_nonneg (poly_pos _).le (by positivity)
  | succ m ih =>
    rw [sum_range_succ',add_zero]
    have he (i : ℕ) : n+(i+1) = n+1+i := by omega
    rw [show (fun i ↦ a (n+(i+1))) = (fun i ↦ a (n+1+i)) from funext (fun i ↦ congrArg a (he i))]
    refine le_trans (add_le_add (ih _ (by omega)) (ha n hn)) ?_
    have hp := mul_le_mul_of_nonneg_right hr'
      (mul_nonneg (poly_pos (n+1)).le (show 0 ≤ r^n by positivity))
    rw [pow_succ]
    linarith [congrArg (fun x ↦ x*r^n) (poly_eq n)]

theorem local_tail (hr : 0 ≤ r) (hr' : r ≤ 3/4) (h0 : a 0 ≤ 1) (h1 : a 1 ≤ C)
    (ha : ∀ i, 2 ≤ i → a i ≤ 2*((i:ℝ)+1)^2*r^i) (hk : 0 < k) :
    ∑ i ∈ range (k+1), a i ≤ exp (C+384*r^2) := by
  refine le_trans ?_ (add_one_le_exp _)
  rw [show k+1 = 2+(k-1) by omega,sum_range_add]
  have h := poly_tail hr hr' ha 2 le_rfl (k-1)
  have he : poly 2 = 384 := by norm_num [poly]
  rw [he] at h
  rw [show (∑ i ∈ range 2, a i) = a 0 + a 1 by simp [sum_range_succ]]
  linarith

theorem finite_geom (hr : 0 ≤ r) (hr' : r ≤ 3/4) (k : ℕ) :
    ∑ i ∈ range (k+1), r^i ≤ 1+4*r := by
  induction k with
  | zero => simp [hr]
  | succ k ih =>
    rw [sum_range_succ',pow_zero]
    simp_rw [pow_succ]
    rw [← sum_mul]
    nlinarith [mul_le_mul_of_nonneg_right ih hr]

theorem finite_geom_exp (hr : 0 ≤ r) (hr' : r ≤ 1) (k : ℕ) :
    ∑ i ∈ range (k+1), r^i ≤ exp (k*r) := by
  refine le_trans ?_ (add_one_le_exp _)
  rw [sum_range_succ',pow_zero]
  refine add_le_add_left (le_trans (sum_le_sum fun i _ ↦
    show r^(i+1) ≤ r by rw [pow_succ]; exact mul_le_of_le_one_left hr (pow_le_one₀ hr hr')) ?_) _
  simp

end
end
end ConductorCutoffs.Euler
