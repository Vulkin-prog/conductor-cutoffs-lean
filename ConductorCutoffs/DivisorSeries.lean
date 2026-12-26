module

public import ConductorCutoffs.DivisorWeights
import PrimeVariance.Divisors
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Summability of the divisor terms in §9

The import from PrimeVariance is only used for the elementary
subpower estimate. Its exponent is chosen after the exponent of
the convergent series has been fixed.
-/

namespace ConductorCutoffs
open Real Finset Filter

@[expose] public section
noncomputable section

/-- All fixed integral moments of the divisor function give convergent
Dirichlet series to the right of one. -/
theorem divisor_series (k : ℕ) {σ : ℝ} (hs : 1 < σ) :
    Summable fun n : ℕ ↦ divisorCount n ^ k / (n : ℝ) ^ σ := by
  let δ := (σ-1)/2
  have hd : 0 < δ := by unfold δ; linarith
  have h1 : 1 < σ - δ := by unfold δ; linarith
  apply (summable_one_div_nat_rpow.mpr h1).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [PrimeVariance.divisor_subpower 1 k hd, eventually_gt_atTop 0] with n hn hn'
  rw [one_mul] at hn
  have hu : 0 < (n : ℝ) := by exact_mod_cast hn'
  unfold divisorCount
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), rpow_sub hu, one_div, inv_div]
  exact div_le_div_of_nonneg_right hn (by positivity)

def seriesMass (σ : ℝ) := ∑' n : ℕ, divisorCount n ^ 4 / (n : ℝ) ^ σ

theorem seriesMass_nonneg (σ : ℝ) : 0 ≤ seriesMass σ :=
  tsum_nonneg fun _ ↦ by unfold divisorCount; positivity

theorem seriesMass_bound {σ : ℝ} (hs : 1 < σ) (T : Finset ℕ) :
    ∑ n ∈ T, divisorCount n ^ 4 / (n : ℝ) ^ σ ≤ seriesMass σ :=
  (divisor_series 4 hs).sum_le_tsum T fun _ _ ↦ by unfold divisorCount; positivity

theorem tailWeight_fourth (T : Finset ℕ) :
    ∑ n ∈ T, tailWeight n ^ 4 ≤ seriesMass (3 / 2) := by
  refine le_trans (le_of_eq ?_) (seriesMass_bound (by norm_num : (1 : ℝ) < 3/2) T)
  refine sum_congr rfl fun n _ ↦ ?_
  rw [tailWeight, div_pow, ← rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

end
end
end ConductorCutoffs
