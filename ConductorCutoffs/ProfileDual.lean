module

public import ConductorCutoffs.ProfileOutside
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! # The dual formula for entropy on all weak profiles (Lemma 2.2) -/

namespace ConductorCutoffs.Profiles
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {b : ι → ℝ}

/-- The density of the absolutely continuous part contributes to entropy.
The full measure, including every singular component, pays for the moment. -/
def entropy (b : ι → ℝ) (ν : Profile ι) : EReal :=
  if InBudget ν then (magnitude b ν : EReal) else ⊥

/-- Lemma 2.2, including the case of zero intensities. -/
theorem dual (hb : ∀ j, 0 ≤ b j) (ν : Profile ι) :
    entropy b ν = ⨅ W : Trial ι, (↑(W.z + I b W + pairing ν W) : EReal) := by
  change entropy b ν = ⨅ W, (objective b ν W : EReal)
  apply le_antisymm
  · refine le_iInf fun W ↦ ?_
    by_cases h : InBudget ν
    · rw [entropy,ite_eq_left h,EReal.coe_le_coe_iff]
      exact objective_ge hb h W
    · rw [entropy,ite_eq_right h]
      exact bot_le
  · by_contra! h
    obtain ⟨R,hR,hr⟩ := EReal.exists_between_coe_real h
    have H : ∃ W, objective b ν W ≤ R := by
      by_cases hh : InBudget ν
      · rw [entropy,ite_eq_left hh,EReal.coe_lt_coe_iff] at hR
        obtain ⟨W,hW⟩ := objective_approx hb hh (sub_pos.mpr hR)
        exact ⟨W,by linarith⟩
      · exact objective_outside hb hh R
    obtain ⟨W,hW⟩ := H
    exact (not_le_of_gt hr) (iInf_le_of_le W (EReal.coe_le_coe_iff.mpr hW))

theorem entropy_usc (hb : ∀ j, 0 ≤ b j) : UpperSemicontinuous (entropy b) := by
  have he : entropy b = fun ν ↦ ⨅ W, (objective b ν W : EReal) := funext (dual hb)
  rw [he]
  exact upperSemicontinuous_iInf fun W ↦
    (continuous_coe_real_ereal.comp (objective_continuous b W)).upperSemicontinuous

/-- A form of the dual formula used in the open covering argument. -/
theorem trial_lt (hb : ∀ j, 0 ≤ b j) {ν : Profile ι} {R : ℝ} (h : entropy b ν < R) :
    ∃ W, objective b ν W < R := by
  rw [dual hb,iInf_lt_iff] at h
  obtain ⟨W,hW⟩ := h
  exact ⟨W,EReal.coe_lt_coe_iff.mp hW⟩

end
end
end ConductorCutoffs.Profiles
