module

public import ConductorCutoffs.ProfileMaximum
public import ConductorCutoffs.ProfileCompact

/-! # A strict gap on every closed set avoiding the optimizer -/

namespace ConductorCutoffs.Profiles
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open scoped Topology

variable {ι : Type*} [Fintype ι] {b : ι → ℝ} {ν : Profile ι} {z t R : ℝ}

theorem score_lt_iff (hb : ∀ j, 0 ≤ b j) :
    score b t ν < ↑R ↔ ∃ W, objective b ν W - t*mass ν < R := by
  by_cases h : InBudget ν
  · rw [score,ite_eq_left h,EReal.coe_lt_coe_iff]
    refine ⟨fun H ↦ ?_,?_⟩
    · have hR : entropy b ν < ↑(R+t*mass ν) := by
        rw [entropy,ite_eq_left h,EReal.coe_lt_coe_iff]
        linarith
      obtain ⟨W,hW⟩ := trial_lt hb hR
      exact ⟨W,by linarith⟩
    · rintro ⟨W,hW⟩
      exact lt_of_le_of_lt (sub_le_sub_right (objective_ge hb h W) _) hW
  · rw [score,ite_eq_right h]
    refine ⟨fun _ ↦ ?_,fun _ ↦ EReal.bot_lt_coe _⟩
    obtain ⟨W,hW⟩ := objective_outside hb h (R+t*mass ν-1)
    exact ⟨W,by linarith⟩

theorem score_open (hb : ∀ j, 0 ≤ b j) (t R : ℝ) :
    IsOpen {ν | score b t ν < ↑R} := by
  simp_rw [score_lt_iff hb,Set.ofPred_exists]
  exact isOpen_iUnion fun W ↦ isOpen_lt ((objective_continuous b W).sub
    (continuous_const.mul mass_continuous)) continuous_const

theorem score_usc (hb : ∀ j, 0 ≤ b j) (t : ℝ) : UpperSemicontinuous (score b t) := by
  intro ν r hr
  obtain ⟨R,hR,hR'⟩ := EReal.exists_between_coe_real hr
  filter_upwards [(score_open hb t R).mem_nhds hR] with ξ hξ
  exact lt_trans hξ hR'

theorem finite_trials (hb : ∀ j, 0 ≤ b j) {K : Set (Profile ι)} (hc : IsCompact K)
    (h : ∀ ν ∈ K, score b t ν < ↑R) :
    ∃ T : Finset (Trial ι), ∀ ν ∈ K, ∃ W ∈ T, objective b ν W - t*mass ν < R := by
  let U (W : Trial ι) := {ν | objective b ν W - t*mass ν < R}
  have ho : ∀ W, IsOpen (U W) := fun W ↦ isOpen_lt ((objective_continuous b W).sub
    (continuous_const.mul mass_continuous)) continuous_const
  obtain ⟨T,hT⟩ := hc.elim_finite_subcover U ho
    (fun ξ hξ ↦ Set.mem_iUnion.mpr ((score_lt_iff hb).mp (h ξ hξ)))
  refine ⟨T,fun ξ hξ ↦ ?_⟩
  obtain ⟨W,hW,hr⟩ := Set.mem_iUnion₂.mp (hT hξ)
  exact ⟨W,hW,hr⟩

/-- The gap applies to the whole closed set, even to profiles with
unbounded or infinite first moment. -/
theorem strict_gap (hb : ∀ j, 0 ≤ b j) (hz : 0 < z) (ht : 0 < z+t)
    (he : z*(z+t) = ∑ j, b j) {F : Set (Profile ι)}
    (hF : IsClosed F) (ho : star hb hz ht ∉ F) :
    ∃ r : ℝ, r < peak (∑ j, b j) z t ∧ ∀ ν ∈ F, score b t ν < r := by
  let P := peak (∑ j, b j) z t
  let U (r : Set.Iio P) := {ν | score b t ν < ↑(r : ℝ)}
  have hc := (compact_budget (ι := ι) 1).inter_right hF
  have ha (ν) (hν : ν ∈ F) : score b t ν < (P : EReal) :=
    lt_of_le_of_ne (score_le hb hz ht ν) fun h ↦
      ho (((unique_maximizer hb hz ht he ν).mp h) ▸ hν)
  let _ : Nonempty (Set.Iio P) := ⟨⟨P-1,sub_lt_self _ one_pos⟩⟩
  have hd : Directed (· ⊆ ·) U := by
    intro x y
    refine ⟨⟨max (x:ℝ) y,max_lt x.property y.property⟩,fun _ h ↦ ?_,fun _ h ↦ ?_⟩
    · exact lt_of_lt_of_le h (EReal.coe_le_coe_iff.mpr (le_max_left ..))
    · exact lt_of_lt_of_le h (EReal.coe_le_coe_iff.mpr (le_max_right ..))
  have hcov : {ν | InBudget ν} ∩ F ⊆ ⋃ r, U r := by
    intro ν hν
    obtain ⟨r,hr,hp⟩ := EReal.exists_between_coe_real (ha ν hν.2)
    exact Set.mem_iUnion.mpr ⟨⟨r,EReal.coe_lt_coe_iff.mp hp⟩,hr⟩
  obtain ⟨r,hr⟩ := hc.elim_directed_cover U (fun _ ↦ score_open hb t _) hcov hd
  refine ⟨r,r.property,fun ν hν ↦ ?_⟩
  by_cases hi : InBudget ν
  · exact hr ⟨hi,hν⟩
  · rw [score,ite_eq_right hi]
    exact EReal.bot_lt_coe _

end
end
end ConductorCutoffs.Profiles
