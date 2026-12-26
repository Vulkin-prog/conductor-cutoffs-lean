module

public import Mathlib.Algebra.Polynomial.Degree.Monomial
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cancelling the second coefficient for Lemma 9.3

We work with the original polynomial and a shifted leading power.
Neither fractional roots of polynomial values nor their derivatives
are needed for the bounded determinant argument.
-/

namespace ConductorCutoffs
open Polynomial Finset

@[expose] public section
noncomputable section

/-- Shift of the leading power. -/
def shift (p : ℝ[X]) : ℝ :=
  p.coeff (p.natDegree - 1) / (p.leadingCoeff * p.natDegree)

def center (p : ℝ[X]) (x : ℝ) := x + shift p

def mainPower (p : ℝ[X]) (x : ℝ) :=
  p.leadingCoeff * center p x ^ p.natDegree

def remainder (p : ℝ[X]) :=
  p - C p.leadingCoeff * (X + C (shift p)) ^ p.natDegree

theorem remainder_eval (p : ℝ[X]) (x : ℝ) :
    (remainder p).eval x = p.eval x - mainPower p x := by
  simp [remainder, mainPower, center]

variable {p : ℝ[X]} {k : ℕ}

theorem remainder_degree (hd : p.natDegree = k + 2) (hp : 0 < p.leadingCoeff) :
    (remainder p).natDegree ≤ k := by
  have hh : (remainder p).natDegree ≤ k + 2 := by
    refine (natDegree_sub_le _ _).trans (max_le hd.le ((natDegree_C_mul_le _ _).trans ?_))
    rw [natDegree_pow, natDegree_X_add_C, mul_one, hd]
  have h1 : (remainder p).coeff (k+2) = 0 := by
    rw [remainder, coeff_sub, coeff_C_mul, coeff_X_add_C_pow, ← hd, coeff_natDegree]
    simp
  have h2 : (remainder p).coeff (k+1) = 0 := by
    rw [remainder, coeff_sub, coeff_C_mul, coeff_X_add_C_pow, shift, hd,
      show k+2-(k+1) = 1 by omega, pow_one, Nat.choose_succ_self_right]
    change p.coeff (k+1) - p.leadingCoeff *
      (p.coeff (k+1) / (p.leadingCoeff * ((k + 2 : ℕ) : ℝ)) * ((k+1+1 : ℕ) : ℝ)) = 0
    rw [show k+1+1 = k+2 by rfl]
    field_simp
    ring
  exact natDegree_le_pred (n := k+1) (natDegree_le_pred hh h1) h2

/-- A coefficient bound on the interval `|x| ≤ 4H`. -/
def polySize (p : ℝ[X]) := ∑ i ∈ range (p.natDegree+1), |p.coeff i| * 4^i

theorem polySize_nonneg (p : ℝ[X]) : 0 ≤ polySize p :=
  sum_nonneg fun _ _ ↦ by positivity

theorem eval_le_size (hdeg : p.natDegree ≤ k) {H x : ℝ} (hh : 1 ≤ H) (hx : |x| ≤ 4*H) :
    |p.eval x| ≤ polySize p * H^k := by
  have h0 := zero_le_one.trans hh
  rw [eval_eq_sum_range, polySize, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
  have hik : i ≤ k := (Nat.le_of_lt_succ (mem_range.mp hi)).trans hdeg
  rw [abs_mul, abs_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (pow_le_pow_left₀ (abs_nonneg x) hx i).trans ((mul_pow _ _ _).le.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh hik) (by positivity)))

/-- A common error constant bounding both the polynomial and its remainder. -/
def shapeSize (p : ℝ[X]) := 1 + polySize p + polySize (remainder p)

theorem shapeSize_one (p : ℝ[X]) : 1 ≤ shapeSize p := by
  unfold shapeSize
  linarith [polySize_nonneg p, polySize_nonneg (remainder p)]

/-- Use `H = Y/2` on the dyad in the article. -/
def OnScale (H x : ℝ) : Prop := 2*H < x ∧ x ≤ 4*H

def LargeScale (p : ℝ[X]) (H : ℝ) : Prop := 1 ≤ H ∧ |shift p| ≤ H

variable {H x : ℝ}

theorem center_lower (hh : LargeScale p H) (hx : OnScale H x) : H ≤ center p x := by
  unfold center
  linarith [hx.1, (abs_le.mp hh.2).1]

theorem eval_bound (hh : LargeScale p H) (hx : OnScale H x) :
    |p.eval x| ≤ shapeSize p * H ^ p.natDegree := by
  have hp := zero_le_one.trans hh.1
  have hx' : 0 ≤ x := by linarith [hx.1]
  refine (eval_le_size le_rfl hh.1 ((abs_of_nonneg hx').le.trans hx.2)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold shapeSize
  linarith [polySize_nonneg (remainder p)]

theorem remainder_bound (hd : p.natDegree = k+2) (hp : 0 < p.leadingCoeff)
    (hh : LargeScale p H) (hx : OnScale H x) :
    |p.eval x - mainPower p x| ≤ shapeSize p * H ^ k := by
  have h0 := zero_le_one.trans hh.1
  have hx' : 0 ≤ x := by linarith [hx.1]
  rw [← remainder_eval]
  refine (eval_le_size (remainder_degree hd hp) hh.1
    ((abs_of_nonneg hx').le.trans hx.2)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold shapeSize
  linarith [polySize_nonneg p]

end
end
end ConductorCutoffs
