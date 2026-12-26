module

public import ConductorCutoffs.Empirical

/-! # The empirical test as a completely multiplicative perturbation -/

namespace ConductorCutoffs.Euler
open Finset Filter Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Primes Profiles
variable {ι : Type*} [Fintype ι] (P : Classes ι) (W : Trial ι) {p n : ℕ} {y : ℝ}

def offset (y : ℝ) (p : ℕ) := readout P (fun j ↦ (W.tests j).w) y p

def total (y : ℝ) (n : ℕ) :=
  n.factorization.sum (fun p e ↦ (e:ℝ) * if y < p then offset P W y p else 0)

def perturb (y : ℝ) (n : ℕ) := exp (-(total P W y n / S y))

theorem total_sum (y : ℝ) (n : ℕ) :
    total P W y n = ∑ p ∈ large n y, (n.factorization p:ℝ) * offset P W y p := by
  simp [total,Finsupp.sum,Nat.support_factorization,large,sum_filter,mul_ite]

theorem total_add (y : ℝ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    total P W y (a*b) = total P W y a + total P W y b := by
  unfold total
  rw [Nat.factorization_mul ha.ne' hb.ne']
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [Nat.cast_add,add_mul])

theorem perturb_tilt (y : ℝ) : Tilt (perturb P W y) := by
  refine ⟨fun _ ↦ exp_pos _,fun ha hb ↦ ?_⟩
  unfold perturb
  rw [total_add P W y ha hb,add_div,neg_add,exp_add]

theorem perturb_eq (hy : 1 < y) (n : ℕ) :
    perturb P W y n = exp (-S y * pairing (emp P y n) W) := by
  rw [perturb,total_sum,pairing,test_emp]
  unfold offset
  have := S_pos hy
  congr 1
  field_simp

theorem perturb_prime (hp : p.Prime) (y : ℝ) :
    perturb P W y p = if y < p then exp (-(offset P W y p / S y)) else 1 := by
  rw [perturb,total_sum,large,hp.primeFactors,sum_filter,sum_singleton]
  split <;> simp [hp.factorization]

open BoundedContinuousFunction in
def allowance := ∑ j, ‖ofCompactSupport (W.tests j).w (W.tests j).cont (W.tests j).compact‖

theorem allowance_nn : 0 ≤ allowance W := sum_nonneg fun _ _ ↦ norm_nonneg _

theorem offset_bound (y : ℝ) (p : ℕ) : |offset P W y p| ≤ allowance W := by
  unfold offset readout allowance
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun j _ ↦ ?_
  split
  · rw [← Real.norm_eq_abs]
    exact BoundedContinuousFunction.norm_coe_le_norm
      (ofCompactSupport (W.tests j).w (W.tests j).cont (W.tests j).compact)
      (ray (point y p))
  · rw [abs_zero]
    exact norm_nonneg _

theorem perturb_small (hp : p.Prime) (h : (p:ℝ) ≤ y) : perturb P W y p = 1 := by
  rw [perturb_prime P W hp y,ite_eq_right (not_lt.mpr h)]

theorem perturb_bound (hy : 1 < y) (hp : p.Prime) :
    perturb P W y p ≤ exp (allowance W / S y) := by
  rw [perturb_prime P W hp y]
  split
  · rw [exp_le_exp,← neg_div]
    exact div_le_div_of_nonneg_right ((neg_le_abs _).trans (offset_bound P W y p)) (S_pos hy).le
  · exact one_le_exp_iff.mpr (div_nonneg (allowance_nn W) (S_pos hy).le)

open scoped Topology in
theorem perturb_limit : Tendsto (fun y ↦ exp (allowance W / S y)) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds.div_atTop S_top (a := allowance W)).rexp

end
end
end ConductorCutoffs.Euler
