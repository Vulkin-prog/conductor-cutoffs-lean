module

public import ConductorCutoffs.GramForm

/-! # Partitioning the indices of a positive form -/

namespace ConductorCutoffs.Gram
open Real Finset Filter
open scoped Matrix.Norms.L2Operator
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {M : ℕ} {s : Finset ℕ} {α : Type*} [DecidableEq α]
    {T : Finset α} {g : ℕ → α} {C : ℝ}

theorem partition (hs : Range s M) (hg : ∀ i ∈ s, g i ∈ T) (x : ℕ → ℝ) :
    form s x ≤ T.card * ∑ a ∈ T, form (s.filter (fun i ↦ g i = a)) x := by
  rw [gram_sq hs]
  simp_rw [gram_sq (hs.subset (filter_subset _ s))]
  rw [sum_comm (s := T),mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  have h := sum_mul_sq_le_sq_mul_sq T (fun _ ↦ (1:ℝ))
    (fun a ↦ row (s.filter (fun i ↦ g i = a)) x j)
  simpa [row,sum_fiberwise_of_maps_to hg] using h

theorem partition_upper (hs : Range s M) (hg : ∀ i ∈ s, g i ∈ T) (x : ℕ → ℝ)
    (hu : ∀ a ∈ T, form (s.filter (fun i ↦ g i = a)) x ≤
      C * energy (s.filter (fun i ↦ g i = a)) x) :
    form s x ≤ (T.card*C) * energy s x := by
  refine (partition hs hg x).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (sum_le_sum hu).trans_eq ?_
  rw [← mul_sum]
  exact congrArg (C * ·) (sum_fiberwise_of_maps_to hg (fun i ↦ x i ^ 2))

theorem partition_lower (hs : Range s M) (hg : ∀ i ∈ s, g i ∈ T) (ht : T.Nonempty)
    (x : ℕ → ℝ) :
    ∃ a ∈ T, form s x ≤ (T.card:ℝ)^2 * form (s.filter (fun i ↦ g i = a)) x := by
  obtain ⟨a,ha,h⟩ := T.exists_max_image (fun b ↦ form (s.filter (fun i ↦ g i = b)) x) ht
  refine ⟨a,ha,(partition hs hg x).trans ?_⟩
  rw [sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa using sum_le_sum h

end
end
end ConductorCutoffs.Gram
