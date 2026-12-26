module

public import ConductorCutoffs.PowerRatios
public import ConductorCutoffs.PolynomialBlocks
public import ConductorCutoffs.Ratios

/-! # Uniform applications to shifted powers -/

namespace ConductorCutoffs.ShiftedPowers
open Finset FreeNumerator FreeNumerator.Conduct Real Restricted
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open scoped Matrix.Norms.L2Operator

variable {k : ℕ} {S : Finset ℕ} {R X M N Q F D : ℝ} {A : Set ℕ}
    {z : Data} {u : Region}

theorem values_norm (hk : 2 ≤ k) (hr : 0 ≤ R) (hs : S ⊆ box R)
    (hf : ∀ n ∈ S, n ∈ family k) :
    ‖gcdMatrix (fun i : S ↦ i.val)‖ ≤ ratioConstant * √2 := by
  have hh := bounded_values hk hr hs hf
  have he (i : S) : (i.val:ℚ) ∈ S.image (fun i : ℕ ↦ (i:ℚ)) := mem_image_of_mem _ i.property
  have ht (i : S) : R ≤ (i.val:ℝ) ∧ (i.val:ℝ) ≤ 2*R := by
    obtain ⟨hl,hu⟩ := (mem_box hr).mp (hs i.property)
    exact ⟨hl.le,hu⟩
  simpa only [mul_one] using RatioBound.gcd_norm hh Subtype.val_injective he
    (by norm_num : (1:ℝ) ≤ 2) ht

/-- Either the moduli or the conductors can be restricted to values
of n^k+1, with no dependence on k in the constant or log exponent. -/
theorem power_blocks (hk : 2 ≤ k) (b : Parameters X M N Q F D) (hz : z.Ok M N Q)
    (hu : u.Ok M N Q) (hs : S ⊆ box Q)
    (hf : (∀ q ∈ S, q ∈ family k) ∨ A ⊆ family k)
    (hβ : ∀ n ∈ box N, ‖z.β n‖ ≤ 1) :
    Q/X^2 * (∑ q ∈ S, ‖Tsum A z u F D q‖^2) ≤
      allowance 1 2 X ^ (2 + layerLoss 3) * (2 * target X N F D + 1/M) := by
  refine bounded_blocks b hz hu hs ?_ hβ
  rcases hf with h|h
  · exact Or.inl (bounded_values hk b.qp.le hs h)
  · refine Or.inr fun R hr ↦ bounded_values hk (cover_pos hr).le (filter_subset _ _) ?_
    exact fun _ hh ↦ h (mem_filter.mp hh).2.1

end
end
end ConductorCutoffs.ShiftedPowers
