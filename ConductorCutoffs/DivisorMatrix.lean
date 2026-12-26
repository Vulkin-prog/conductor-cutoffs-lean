module

public import ConductorCutoffs.HarmonicMoments
public import ConductorCutoffs.Ratios
public import ConductorCutoffs.RatioCodes
import Mathlib.Tactic.Positivity

/-! # A norm estimate with divisor weights from ratio multiplicity alone -/

namespace ConductorCutoffs
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator

@[expose] public section
noncomputable section

def divisorKernel (a : ℝ) (m n : ℕ) :=
  let u := topPart m n
  let v := topPart n m
  divisorCount u ^ a * divisorCount v ^ a / √((u : ℝ) * v)

theorem divisorKernel_self (a : ℝ) {n : ℕ} (hn : 0 < n) :
    divisorKernel a n n = 1 := by
  simp [divisorKernel, topPart, div_self (by positivity : (n : ℚ) ≠ 0), divisorCount]

def ratioWeight (a : ℝ) (n : ℕ) := divisorCount n ^ (2*a) / n

theorem ratioWeight_nn (a : ℝ) (n : ℕ) : 0 ≤ ratioWeight a n :=
  div_nonneg (Real.rpow_nonneg (divisorCount_nn _) _) (Nat.cast_nonneg _)

theorem divisorKernel_sq (a : ℝ) (m n : ℕ) :
    (divisorKernel a m n)^2 = ratioWeight a (topPart m n) * ratioWeight a (topPart n m) := by
  unfold divisorKernel ratioWeight
  dsimp only
  rw [div_pow, sq_sqrt (by positivity), mul_pow, div_mul_div_comm, mul_comm 2 a,
    Real.rpow_mul (divisorCount_nn _), Real.rpow_mul (divisorCount_nn _),
    Real.rpow_two, Real.rpow_two]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → ℕ}
    {A : Finset ℚ} {D : ℝ} {N : ℕ}

def divisorMatrix (a : ℝ) (V : ι → ℕ) : Matrix ι ι ℂ :=
  Matrix.of (fun i j ↦ (divisorKernel a (V i) (V j) : ℂ))

/-- The diagonal term is separated even on an empty index set. -/
theorem off_norm_le {M : Matrix ι ι ℂ} {B : ℝ} (hb : 0 ≤ B)
    (hd : ∀ i, M i i = 1)
    (hs : ∑ p ∈ offPairs ι, ‖M p.1 p.2‖^2 ≤ B^2) : ‖M‖ ≤ 1 + B := by
  have he : ∑ i, ∑ j, ‖(M - 1) i j‖^2 ≤ B^2 := by
    rw [← Fintype.sum_prod_type (fun p ↦ ‖(M-1) p.1 p.2‖^2)]
    refine le_trans (le_of_eq ?_) hs
    rw [offPairs, sum_filter]
    refine sum_congr rfl fun p _ ↦ ?_
    by_cases h : p.1 = p.2
    · simp [h, hd]
    · simp [h]
  have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [← l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.norm_id_le
  have h2 : ‖M - 1‖ ≤ B := by
    rw [← l2_opNorm_toEuclideanCLM]
    apply ContinuousLinearMap.opNorm_le_bound _ hb
    intro x
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he
      (sum_nonneg (fun _ _ ↦ sq_nonneg _)))
    rw [sum_mul]
    refine sum_le_sum fun i _ ↦ ?_
    rw [ofLp_toEuclideanCLM, mulVec, dotProduct]
    refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq univ (fun j ↦ ‖(M-1) i j‖)
      (fun j ↦ ‖x j‖))
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq
      (sum_congr rfl (fun _ _ ↦ norm_mul _ _))) _
  exact (le_of_eq (congrArg norm (add_sub_cancel 1 M).symm)).trans
    ((norm_add_le 1 (M-1)).trans (add_le_add h1 h2))

def logExponent (a : ℝ) : ℕ := 2^⌈2*a⌉₊

/-- This weighted estimate requires no lower bound on the sizes except positivity. -/
theorem RatioBound.divisor_norm (h : RatioBound A D) (hi : Function.Injective V)
    (hs : ∀ i, (V i : ℚ) ∈ A) (hn : 1 ≤ N) (hb : ∀ i, V i ≤ N) (a : ℝ) :
    ‖divisorMatrix a V‖ ≤ 1 + √D * (1 + log N)^logExponent a := by
  have hd := h.positive
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr hn : (1:ℝ) ≤ N)
  apply off_norm_le (by positivity)
  · intro i
    have hv : 0 < V i := by exact_mod_cast h.pos _ (hs i)
    simp [divisorMatrix,divisorKernel_self a hv]
  · have h1 := h.indexed_codes hi hs hb _ (ratioWeight_nn a)
    simp only [divisorMatrix, Matrix.of_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      divisorKernel_sq]
    rw [mul_pow, sq_sqrt hd.le]
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (sum_nonneg fun _ _ ↦ ratioWeight_nn a _) (divisor_harmonic_moment (2*a) N) _) hd.le)

end
end
end ConductorCutoffs
