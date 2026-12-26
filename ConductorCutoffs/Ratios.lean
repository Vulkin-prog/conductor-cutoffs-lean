module

public import ConductorCutoffs.Operator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Theorem 9.1 on bounded ratio multiplicities

The norm used here is the operator norm on finite-dimensional complex
Euclidean space. Arbitrary complex phases bounded by the kernel are allowed.
-/

namespace ConductorCutoffs
open Real Finset
open scoped Matrix.Norms.L2Operator

@[expose] public section
noncomputable section

def ratioConstant := 8192 * crossConstant

theorem ratioConstant_pos : 0 < ratioConstant := mul_pos (by norm_num) crossConstant_pos

/-- The classical normalized GCD kernel. -/
def gcdKernel (m n : ℕ) := (m.gcd n : ℝ) / √((m : ℝ)*n)

theorem gcdKernel_nonneg (m n : ℕ) : 0 ≤ gcdKernel m n := by
  unfold gcdKernel
  positivity

theorem gcdKernel_le_height {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {C : ℝ} (hc : 0 ≤ C) (h1 : (m : ℝ) ≤ C*n) (h2 : (n : ℝ) ≤ C*m) :
    gcdKernel m n ≤ √C * heightKernel m n := by
  have he : (↑(max m n) : ℝ) ≤ √C * √((m : ℝ)*n) := by
    rw [← sqrt_mul hc, le_sqrt (Nat.cast_nonneg _) (by positivity), Nat.cast_max]
    rcases le_total (m : ℝ) n with h | h
    · rw [max_eq_right h]
      exact (le_of_eq (sq _)).trans ((mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg n)).trans_eq
        (mul_assoc _ _ _))
    · rw [max_eq_left h]
      exact (le_of_eq (sq _)).trans ((mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg m)).trans_eq
        (by ring))
  have hp := hm.trans_le (le_max_left m n)
  rw [gcdKernel, heightKernel_nat hm hn, ← mul_div_assoc, div_le_div_iff₀ (by positivity)
    (by positivity)]
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_eq (by ring)

variable {A : Finset ℚ} {D : ℝ}

theorem RatioBound.rectangles (h : RatioBound A D) :
    RectangleBound A heightKernel (crossConstant * √D) :=
  ⟨mul_nonneg crossConstant_pos.le (sqrt_nonneg _), fun _ _ _ _ ↦ heightKernel_nonneg _ _,
    fun _ _ _ _ ↦ height_kernel_symm _ _, fun _ hi _ hj ↦ h.cross hi hj⟩

/-- The rational height matrix on the set itself. -/
def heightMatrix (A : Finset ℚ) : Matrix A A ℂ :=
  Matrix.of (fun v u ↦ (heightKernel v.val u.val : ℂ))

/-- The second conclusion of Theorem 9.1. -/
theorem RatioBound.height_norm (h : RatioBound A D) :
    ‖heightMatrix A‖ ≤ ratioConstant * √D := by
  have hh := h.rectangles.reindex (univ : Finset A) Subtype.val
    Subtype.val_injective.injOn (fun a _ ↦ a.property)
  rw [ratioConstant, mul_assoc]
  apply hh.operator
  intro a b
  rw [heightMatrix, Matrix.of_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (heightKernel_nonneg _ _)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → ℕ} {C : ℝ}

def gcdMatrix (V : ι → ℕ) : Matrix ι ι ℂ :=
  Matrix.of (fun a b ↦ (gcdKernel (V a) (V b) : ℂ))

/-- Uniform domination holds for every complex matrix below the GCD kernel. -/
theorem RatioBound.dominated (h : RatioBound A D) (hinj : Function.Injective V)
    (hs : ∀ a, (V a : ℚ) ∈ A) (hc : 0 ≤ C) (hv : ∀ a b, (V a : ℝ) ≤ C * V b)
    {M : Matrix ι ι ℂ} (hm : ∀ a b, ‖M a b‖ ≤ gcdKernel (V a) (V b)) :
    ‖M‖ ≤ ratioConstant * √(C*D) := by
  have hh := h.rectangles.reindex (univ : Finset ι) (fun a ↦ (V a : ℚ))
    (fun _ _ _ _ e ↦ hinj (Nat.cast_injective e)) (fun a _ ↦ hs a)
  have hp (a) : 0 < V a := by exact_mod_cast h.pos _ (hs a)
  have hb := (hh.scale (sqrt_nonneg C)).operator (M := M)
    (fun a b ↦ (hm a b).trans (gcdKernel_le_height (hp a) (hp b) hc (hv a b) (hv b a)))
  rw [sqrt_mul hc, ratioConstant]
  exact hb.trans_eq (by ring)

/-- Equation (ratio-norm) on an arbitrary subset of a multiplicative interval. -/
theorem RatioBound.gcd_norm (h : RatioBound A D) (hinj : Function.Injective V)
    (hs : ∀ a, (V a : ℚ) ∈ A) {U : ℝ} (hc : 1 ≤ C)
    (hv : ∀ a, U ≤ (V a : ℝ) ∧ (V a : ℝ) ≤ C*U) :
    ‖gcdMatrix V‖ ≤ ratioConstant * √(C*D) := by
  have hc' := zero_le_one.trans hc
  refine h.dominated hinj hs hc' (fun a b ↦
    (hv a).2.trans (mul_le_mul_of_nonneg_left (hv b).1 hc')) ?_
  intro a b
  rw [gcdMatrix, Matrix.of_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (gcdKernel_nonneg _ _)]

end
end
end ConductorCutoffs
