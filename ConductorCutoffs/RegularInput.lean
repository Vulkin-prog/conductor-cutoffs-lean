module

public import ConductorCutoffs.RegularSampling

/-! # Fixed constants for a fixed pointwise selection recipe -/

namespace ConductorCutoffs.Cells
open Real Finset Filter MeasureTheory Primes Profiles
open scoped ENNReal NNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} {P : Classes ι} {ν ξ : Profile ι} {y B ε δ η α θ : ℝ} {m n p : ℕ}
variable {t : Finset Cell} {k l : ι × Cell} {f : ι × Cell → ℝ}
open Resonator
variable {L : Finset (Probe ι)} {ρ r : ℝ} {a : Finset ℕ}
variable {G F : ι × Cell → ℝ → ℝ} {w : ι → ℝ → ℝ}
variable [Fintype ι]

theorem Regular.window (h : Regular ν B δ t G) (P : Classes ι) :
    ∃ C, ∀ y, 1 < y → Window P y B C (pool P t y) (recipe P t G y) := by
  have hh (k : ι × Cell) (hk : k ∈ tiles t) : ∀ᶠ C : ℝ in atTop,
      ∀ x ∈ Set.Icc k.2.a k.2.b, tune P G k x ≤ C := by
    obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr k.2.strict.le)
      (h.tune_cont P (mem_tiles.mp hk))
    filter_upwards [eventually_ge_atTop (tune P G k x)] with C hC z hz
    exact (hx hz).trans hC
  obtain ⟨C,hC⟩ := ((eventually_all_finset (tiles t)).mpr hh).exists
  refine ⟨C,fun y hy ↦ ?_⟩
  have hw := h.toMesh.window P ν 1 hy
  have hs := S_pos hy
  refine ⟨⟨hw.primes,?_⟩,hw.low,hw.high,hw.allowed,?_⟩
  · intro p hp
    obtain ⟨k,hk,h'⟩ := mem_biUnion.mp hp
    rw [recipe,h.toMesh.marker_eq hy hk h',tune]
    positivity
  intro p hp
  have hp' := (zero_lt_one.trans hy).trans (hw.low p hp)
  obtain ⟨k,hk,h'⟩ := mem_biUnion.mp hp
  rw [recipe,h.toMesh.marker_eq hy hk h',div_mul_cancel₀ _ (sqrt_pos_of_pos hp').ne']
  have hu := point_mem hy h'
  exact mul_le_mul_of_nonneg_right (hC k hk _ ⟨hu.1.le,hu.2⟩) hs.le

theorem Regular.sizes (h : Regular ν B δ t G) (P : Classes ι) :
    Tendsto (fun y ↦ size (pool P t y) (recipe P t G y) / S y^2)
      atTop (𝓝 (mass ν)) := by
  have he : Cells.readings ν 1 = mass ν := by
    simp [Cells.readings,mass]
  rw [← he]
  apply (h.means P (w := 1) (fun _ ↦ integrable_const 1) (fun _ ↦ continuous_const)).congr'
  filter_upwards [eventually_gt_atTop 1] with y hy
  unfold mean size
  congr 1
  refine sum_congr rfl fun p hp ↦ ?_
  obtain ⟨k,hk,hp⟩ := mem_biUnion.mp hp
  rw [mark,h.toMesh.marker_eq hy hk hp,Pi.one_apply,Pi.one_apply,mul_one]

theorem Regular.input (h : Regular ν B δ t G) (P : Classes ι) (hi : InBudget ν) :
    ∃ C K, 0 < K ∧ ∀ r < magnitude P.b ν, ∃ l, r < l ∧
      ∀ᶠ y : ℝ in atTop, Data P y B C K l (pool P t y) (recipe P t G y) := by
  obtain ⟨C,hC⟩ := h.window P
  let K := |magnitude P.b ν|+1
  have hk : magnitude P.b ν < K := (le_abs_self _).trans_lt (lt_add_one _)
  have hs : mass ν < 2 := (Transition.mass_upper hi).trans_lt (by norm_num)
  refine ⟨C,K,show 0 < |magnitude P.b ν|+1 by positivity,fun r hr ↦ ?_⟩
  obtain ⟨l,hl,hr'⟩ := exists_between hr
  refine ⟨l,hl,?_⟩
  filter_upwards [eventually_gt_atTop 1,(h.sizes P).eventually (gt_mem_nhds hs),
    (h.gains P hi).eventually (gt_mem_nhds hk),
    (h.gains P hi).eventually (lt_mem_nhds hr')] with y hy h₀ h₁ h₂
  have hp := S_pos hy
  exact ⟨hC y hy,((div_lt_iff₀ (sq_pos_of_pos hp)).mp h₀).le,
    ((lt_div_iff₀ hp).mp h₂).le,((div_lt_iff₀ hp).mp h₁).le⟩

end
end
end ConductorCutoffs.Cells
