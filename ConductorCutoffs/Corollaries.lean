module

public import ConductorCutoffs.ComparisonLower
public import ConductorCutoffs.ProfileEnvelope
public import ConductorCutoffs.ProfileRange

/-! # Witnesses for the lower bound and the parameter of the entropy curve -/

namespace ConductorCutoffs
open FreeNumerator.Conduct Real Examples
@[expose] public section
noncomputable section

/-- Full rectangles suffice for the lower estimate of Theorem 1.1. -/
theorem full_lower :
    ∃ Z c : ℝ, 0 < Z ∧ 0 < c ∧ ∀ {X M N Q F D : ℝ}, Parameters X M N Q F D →
      Z ≤ M → Z ≤ N → Z ≤ min F D → max F D ≤ Q →
      ∃ z : Data, z.Ok M N Q ∧ (full M N).Ok M N Q ∧
        c * target X N F D ≤ errorMean X Q F D 2 z (full M N) ^ 2 := by
  exact ⟨threshold, lowerConstant, threshold_pos, lowerConstant_pos, fun b ↦ comparison_witness b⟩

namespace Profiles
open MeasureTheory

/-- The parameter runs through the whole interior and gives the exact envelope. -/
theorem parametrization :
    let f := fun t : ℝ ↦ ∫ x, starDensity 1 (slope 1 t) t x ∂length
    StrictAnti f ∧ Set.range f = Set.Ioo 0 1 ∧
      ∀ t, envelope (f t) = 2 * price 1 (slope 1 t) (fun _ ↦ t) := by
  have he : (fun t : ℝ ↦ ∫ x, starDensity 1 (slope 1 t) t x ∂length) = h :=
    funext fun t ↦ (h_eq t).symm
  rw [he]
  exact ⟨h_strictAnti,h_range,param⟩

end Profiles

end
end
end ConductorCutoffs
