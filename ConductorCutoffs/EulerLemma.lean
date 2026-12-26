module

public import ConductorCutoffs.EulerFirst

/-! # Uniform forms of Lemma 5.1 and the input to the matrix estimate -/

namespace ConductorCutoffs.Euler
open Finset Filter Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Primes Profiles
variable {ι : Type*} [Fintype ι] (P : Classes ι) (W : Trial ι) {p n : ℕ} {y : ℝ}

open FreeNumerator

/-- The submultiplicative sieve weight in (choice), extended by zero. -/
def choice (y : ℝ) := induced P.admissible (mainWeight P W y) (perturb P W y)

theorem choice_eq (hy : 1 < y) (ha : P.admissible n) :
    choice P W y n = mainWeight P W y n * J (mainWeight P W y) n ^ 2 *
      exp (-S y * pairing (emp P y n) W) := by
  rw [choice,induced,ite_eq_left ha,perturb_eq P W hy]

theorem choice_weight (y : ℝ) : Sieve.Weight (choice P W y) :=
  induced_weight P.down (main_tilt P W y) (perturb_tilt P W y)

variable {A ε X N : ℝ}

theorem power_range (hy : 1 < y) (hx : X ≤ (exp y)^A) :
    2*X ≤ exp ((A+1)*y) := by
  rw [Real.rpow_def_of_pos (exp_pos y),log_exp,mul_comm y A] at hx
  rw [add_mul,one_mul,exp_add,mul_comm (exp (A*y))]
  exact (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2)).trans
    (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp y]) (exp_pos _).le)

/-- Both induction costs are bounded uniformly in X and N. -/
theorem induction_costs (hA : 0 < A) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ {v : ℕ → ℝ}, Perturbation W y v →
      ∀ {X N : ℝ}, X ≤ (exp y)^A → N ≤ X →
        D₁ X (induced P.admissible (mainWeight P W y) v) Z ≤ exp ((I P.b W + ε)*S y) ∧
        D₂ N (induced P.admissible (mainWeight P W y) v) Z ≤ exp (ε*S y) := by
  filter_upwards [D₁_uniform P W (show 0 < A+1 by positivity) he,D₂_uniform (A+1) he,
    uniform_conditions P W,eventually_gt_atTop 1] with y h₁ h₂ hc hy v hv X N hx hn
  exact ⟨h₁ hv (power_range hy hx),h₂ (power_range hy (hn.trans hx)) (hc hv)⟩

/-- Lemma 5.1. The error bound is simultaneous for the three estimates. -/
theorem euler (hA : 0 < A) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop,
      (∀ {n : ℕ}, 0 < n → (n:ℝ) ≤ exp y →
        J (mainWeight P W y) n * exp (-S y * pairing (emp P y n) W) ≤ exp ((W.z+ε)*S y)) ∧
      (∀ {X N : ℝ}, X ≤ (exp y)^A → N ≤ X →
        D₁ X (choice P W y) Z ≤ exp ((I P.b W + ε)*S y) ∧
        D₂ N (choice P W y) Z ≤ exp (ε*S y)) := by
  filter_upwards [firstEuler P W he,induction_costs P W hA he,eventually_gt_atTop 1]
    with y h₁ h₂ hy
  exact ⟨h₁,h₂ (shifted P W hy)⟩

def matrixCost (y : ℝ) :=
  ∑ m ∈ upto (exp y) with P.admissible m, mainWeight P W y m / m

theorem matrix_cost (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, matrixCost P W y ≤ exp ((I P.b W + ε)*S y) := by
  filter_upwards [induction_costs P W (A := 1) zero_lt_one he,eventually_gt_atTop 1]
    with y hh hy
  have hw := main_tilt P W y
  have hn := neutral W hy
  have ht := induced_weight P.down hw hn.tilt
  have hx : exp y / 2 ≤ (exp y)^(1:ℝ) := by rw [Real.rpow_one]; linarith [exp_pos y]
  refine le_trans ?_ (hh hn hx le_rfl).1
  rw [matrixCost,D₁,show 2*(exp y/2) = exp y by ring]
  refine le_trans (sum_le_sum (g := fun n ↦
    E (induced P.admissible (mainWeight P W y) (fun _ ↦ 1)) Z n / n) ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun n h _ ↦
      div_nonneg ((E_weight ht Z_tilt).nn (upto_pos h)) (Nat.cast_nonneg _)))
  intro n h
  obtain ⟨hn',ha⟩ := mem_filter.mp h
  have hp := upto_pos hn'
  rw [E,induced,ite_eq_left ha,mul_one]
  have hw' := hw.pos hp
  have hj := J_ge hw hp
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [mul_assoc]
  exact le_mul_of_one_le_right hw'.le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hj) (localCost_lower Z_tilt _))

end
end
end ConductorCutoffs.Euler
