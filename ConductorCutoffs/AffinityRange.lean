module

public import ConductorCutoffs.AffinityApprox

/-! # Uniform bounds for every positive test with compact deviation -/

namespace ConductorCutoffs.Affinity
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω]
    {t : Ω → ℝ} {z : ℝ}

theorem bounded (hc : Continuous t) (hk : HasCompactSupport (fun x ↦ t x-z))
    (ht : ∀ x, 0 < t x) : ∃ e : ℝ, 0 < e ∧ Between e t := by
  rcases isEmpty_or_nonempty Ω with h|hn
  · exact ⟨1,one_pos,hc.measurable,isEmptyElim,isEmptyElim⟩
  let x₀ : Ω := Classical.choice hn
  have H := (hk.isCompact_range (hc.sub continuous_const)).image
      (show Continuous (fun x : ℝ ↦ x+z) from continuous_id.add continuous_const)
  rw [← Set.range_comp] at H
  simp only [Function.comp_def,sub_add_cancel] at H
  obtain ⟨_,⟨x,rfl⟩,hl⟩ := H.exists_isMinOn ⟨t x₀,x₀,rfl⟩ continuous_id.continuousOn
  obtain ⟨_,⟨y,rfl⟩,hu⟩ := H.exists_isMaxOn ⟨t x₀,x₀,rfl⟩ continuous_id.continuousOn
  let e := min (t x) (1/t y)
  have he : 0 < e := lt_min (ht x) (one_div_pos.mpr (ht y))
  refine ⟨e,he,hc.measurable,fun a ↦ le_trans (min_le_left ..) (hl (show t a ∈ Set.range t from ⟨a,rfl⟩)),fun a ↦ ?_⟩
  refine le_trans (show t a ≤ t y from hu (show t a ∈ Set.range t from ⟨a,rfl⟩)) ?_
  rw [le_div_iff₀ he,mul_comm]
  exact (le_div_iff₀ (ht y)).mp (min_le_right ..)

end
end
end ConductorCutoffs.Affinity
