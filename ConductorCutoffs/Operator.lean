module

public import ConductorCutoffs.Weighted
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The Euclidean operator norm from two restricted estimates

The kernel only needs to majorize the absolute values of the matrix
entries. The matrix itself need not be real or self-adjoint.
-/

namespace ConductorCutoffs
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator

@[expose] public section
noncomputable section

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
  {W : ι → ι → ℝ} {C : ℝ} {M : Matrix ι ι 𝕜}

theorem matrix_energy (hw : ∀ a b, ‖M a b‖ ≤ W a b) (x : EuclideanSpace 𝕜 ι) :
    ‖toEuclideanCLM (𝕜 := 𝕜) (n := ι) M x‖ ^ 2 ≤ ∑ a, ∑ b, ‖toEuclideanCLM (𝕜 := 𝕜) (n := ι) M x a‖ * ‖x b‖ * W a b := by
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun a _ ↦ ?_
  have he : ‖toEuclideanCLM (𝕜 := 𝕜) (n := ι) M x a‖ ≤ ∑ b, ‖x b‖ * W a b := by
    rw [ofLp_toEuclideanCLM, mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (sum_le_sum fun b _ ↦ ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hw a b) (norm_nonneg _)
  rw [sq]
  refine (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq ?_
  simp only [mul_sum, mul_assoc]

theorem RectangleBound.action (h : RectangleBound univ W C)
    (hw : ∀ a b, ‖M a b‖ ≤ W a b) (x : EuclideanSpace 𝕜 ι) :
    ‖toEuclideanCLM (𝕜 := 𝕜) (n := ι) M x‖ ≤ (8192*C) * ‖x‖ := by
  have he := matrix_energy hw x
  have hc := h.constant
  have hs (r : ℝ) (hr : 0 ≤ r) :
      r * ‖toEuclideanCLM (𝕜 := 𝕜) (n := ι) M x‖ ^ 2 ≤ (4096*C) * (‖toEuclideanCLM (𝕜 := 𝕜) (n := ι) M x‖^2 + r^2 * ‖x‖^2) := by
    refine (mul_le_mul_of_nonneg_left he hr).trans ?_
    have hb := h.weighted (fun a ↦ ‖toEuclideanCLM (𝕜 := 𝕜) (n := ι) M x a‖) (fun b ↦ r * ‖x b‖)
      (fun a _ ↦ norm_nonneg _) (fun b _ ↦ mul_nonneg hr (norm_nonneg _))
    simp only [mul_pow, ← mul_sum, ← EuclideanSpace.norm_sq_eq] at hb
    refine le_trans (le_of_eq ?_) hb
    rw [mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun b _ ↦ by ring
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp
  rcases hc.eq_or_lt with h0 | hp
  · subst C
    simpa using hs 1 zero_le_one
  apply le_of_mul_le_mul_left _ (show 0 < 4096*C by positivity)
  linarith only [hs (8192*C) (by positivity)]

/-- A uniform `ℓ² → ℓ²` estimate in Mathlib's L2 operator norm. -/
theorem RectangleBound.operator (h : RectangleBound univ W C) (hw : ∀ a b, ‖M a b‖ ≤ W a b) :
    ‖M‖ ≤ 8192*C := by
  have hc := h.constant
  rw [← l2_opNorm_toEuclideanCLM]
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (h.action hw)

end
end
end ConductorCutoffs
