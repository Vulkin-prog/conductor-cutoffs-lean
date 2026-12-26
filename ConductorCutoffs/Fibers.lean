module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Two weighted counting identities -/

namespace ConductorCutoffs
open Finset

@[expose] public section

variable {ι κ : Type*} [DecidableEq κ]

/-- A summand depending only on the image can be counted by fibers. -/
theorem sum_by_fibers (s : Finset ι) (t : Finset κ) (g : ι → κ) (f : κ → ℝ)
    (hg : ∀ i ∈ s, g i ∈ t) :
    ∑ i ∈ s, f (g i) = ∑ j ∈ t, ((s.filter (fun i ↦ g i = j)).card : ℝ) * f j := by
  rw [← sum_fiberwise_of_maps_to hg (fun i ↦ f (g i))]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun i hi ↦ congrArg f (mem_filter.mp hi).2

theorem sum_by_fibers_le (s : Finset ι) (t : Finset κ) (g : ι → κ) (f : κ → ℝ)
    (hg : ∀ i ∈ s, g i ∈ t) (hf : ∀ j ∈ t, 0 ≤ f j) (b : κ → ℝ)
    (hb : ∀ j ∈ t, ((s.filter (fun i ↦ g i = j)).card : ℝ) ≤ b j) :
    ∑ i ∈ s, f (g i) ≤ ∑ j ∈ t, b j * f j := by
  rw [sum_by_fibers s t g f hg]
  exact sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hb j hj) (hf j hj)

/-- First sum over a family of finite sets, then count how many sets
contain each point in their union. -/
theorem sum_by_membership (s : Finset ι) (u : ι → Finset κ) (f : κ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ u i, f j =
      ∑ j ∈ s.biUnion u, ((s.filter (fun i ↦ j ∈ u i)).card : ℝ) * f j := by
  have he (i) (hi : i ∈ s) :
      ∑ j ∈ u i, f j = ∑ j ∈ s.biUnion u, if j ∈ u i then f j else 0 := by
    have hu : u i ⊆ s.biUnion u := fun j hj ↦ mem_biUnion.mpr ⟨i,hi,hj⟩
    rw [sum_ite_mem, inter_eq_right.mpr hu]
  rw [sum_congr rfl he, sum_comm]
  exact sum_congr rfl fun j _ ↦ by rw [← sum_filter, sum_const, nsmul_eq_mul]

end
end ConductorCutoffs
