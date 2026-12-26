module

public import ConductorCutoffs.RegularInput

/-! # Bounded test functions for the pointwise selection recipe -/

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

def tiltTest (B : ℝ) (_ : ι) (x : ℝ) := x/B

def Probe.read (c : Probe ι) (j : ι) (x : ℝ) := if j = c.j then c.f (ray x) else 0

def required (B : ℝ) (L : Finset (Probe ι)) :=
  insert 1 (insert (tiltTest B) (L.image Probe.read))

theorem test_properties (hw : w ∈ required B L) (hb : 0 < B)
    (hi : ∀ j, Integrable u (ν j : Measure Ray)) (j : ι) :
    Continuous (w j) ∧ Integrable (fun x ↦ w j (u x)) (ν j : Measure Ray) ∧
      ∀ x ∈ Set.Icc (1:ℝ) B, |w j x| ≤ 1 := by
  rcases mem_insert.mp hw with rfl|hw
  · exact ⟨continuous_const,integrable_const _,fun _ _ ↦ by simp⟩
  rcases mem_insert.mp hw with rfl|hw
  · refine ⟨continuous_id.div_const _,(hi _).div_const _,fun x hx ↦ ?_⟩
    rw [tiltTest,abs_of_pos (div_pos (zero_lt_one.trans_le hx.1) hb)]
    exact (div_le_one hb).mpr hx.2
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hw
  unfold Probe.read
  by_cases hh : j = c.j
  · subst j
    simp only [ite_true,ray_val]
    exact ⟨c.f.continuous.comp ray_cont,c.f.integrable _,fun x _ ↦ c.bound _⟩
  simp [hh,continuous_const]

variable [Fintype ι]

theorem readings_unit (ν : Profile ι) : readings ν 1 = mass ν := by
  simp [readings,mass]

theorem readings_tilt (ν : Profile ι) (B : ℝ) :
    readings ν (tiltTest B) = first ν/B := by
  simp only [readings,tiltTest,integral_div,first,Profiles.moment,Finset.sum_div]

theorem Probe.readings_eq (c : Probe ι) (ν : Profile ι) : readings ν c.read = c.eval ν := by
  rw [readings,sum_eq_single c.j]
  · simp [read,ray_val,eval]
  · exact fun j _ hj ↦ by simp [read,hj]
  simp

def signedTests (P : Classes ι) (t : Finset Cell) (L : Finset (Probe ι)) (y B : ℝ) :=
  let T := (required B L).image (mark P t y)
  T ∪ T.image (fun f ↦ -f)

theorem signed_card (P : Classes ι) (t : Finset Cell) (L : Finset (Probe ι)) (y B : ℝ) :
    (signedTests P t L y B).card ≤ 2*(required B L).card := by
  rw [two_mul]
  exact (card_union_le ..).trans (add_le_add card_image_le (card_image_le.trans card_image_le))

theorem Regular.tests_bound (h : Regular ν B δ t G) (hi : InBudget ν) (hb : 0 < B)
    (P : Classes ι) (L : Finset (Probe ι)) (hy : 1 < y) :
    ∀ f ∈ signedTests P t L y B, ∀ p ∈ pool P t y, |f p| ≤ 1 := by
  intro f hf p hp
  have hh (f : ℕ → ℝ) (hf : f ∈ (required B L).image (mark P t y)) : |f p| ≤ 1 := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hf
    obtain ⟨k,hk,h'⟩ := mem_biUnion.mp hp
    rw [mark,h.toMesh.marker_eq hy hk h']
    have hv := point_mem hy h'
    exact (test_properties hw hb hi.1 _).2.2 _
      ⟨k.2.one.trans hv.1.le,hv.2.trans (h.high _ (mem_tiles.mp hk))⟩
  rcases mem_union.mp hf with h'|h'
  · exact hh _ h'
  obtain ⟨g,hg,rfl⟩ := mem_image.mp h'
  rw [Pi.neg_apply,abs_neg]
  exact hh g hg

end
end
end ConductorCutoffs.Cells
