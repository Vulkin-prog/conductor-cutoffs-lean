module

public import ConductorCutoffs.TileLimits

/-! # A single fixed family of signed tile tests -/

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

def edge (B : ℝ) (k : ι × Cell) := k.2.b / B

def Probe.sample (c : Probe ι) (k : ι × Cell) :=
  if k.1 = c.j then c.f k.2.left else 0

def basic (B : ℝ) (L : Finset (Probe ι)) :=
  insert 1 (insert (edge B) (L.image Probe.sample))

def signed (B : ℝ) (L : Finset (Probe ι)) :=
  basic B L ∪ (basic B L).image (fun f ↦ -f)

theorem basic_bound (h : Mesh B δ t) (hb : 0 < B) (hf : f ∈ basic B L)
    (hk : k.2 ∈ t) : |f k| ≤ 1 := by
  rcases mem_insert.mp hf with rfl|hf
  · simp
  rcases mem_insert.mp hf with rfl|hf
  · have hpos := (zero_lt_one.trans_le k.2.one).trans k.2.strict
    rw [edge,abs_of_pos (div_pos hpos hb)]
    exact (div_le_one hb).mpr (h.high _ hk)
  obtain ⟨c,_,rfl⟩ := mem_image.mp hf
  unfold Probe.sample
  split
  · exact c.bound _
  simp

variable [Fintype ι]

def tests (P : Classes ι) (t : Finset Cell) (y B : ℝ) (L : Finset (Probe ι)) :=
  (signed B L).image (label P t y)

def survivors (P : Classes ι) (ν : Profile ι) (t : Finset Cell) (L : Finset (Probe ι))
    (y B α ρ : ℝ) :=
  retained (pool P t y) (amp P ν t α y) (tests P t y B L) (ρ*S y^2)

theorem Mesh.tests_bound (h : Mesh B δ t) (hb : 0 < B) (hy : 1 < y)
    (P : Classes ι) (L : Finset (Probe ι)) :
    ∀ f ∈ tests P t y B L, ∀ p ∈ pool P t y, |f p| ≤ 1 := by
  intro f hf p hp
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
  obtain ⟨k,hk,hp⟩ := mem_biUnion.mp hp
  rw [h.label_eq hy hk hp]
  rcases mem_union.mp hg with hg|hg
  · exact basic_bound h hb hg (mem_tiles.mp hk)
  obtain ⟨g,hg₀,rfl⟩ := mem_image.mp hg
  rw [Pi.neg_apply,abs_neg]
  exact basic_bound h hb hg₀ (mem_tiles.mp hk)

theorem Mesh.control (h : Mesh B δ t) (P : Classes ι) (ν : Profile ι) (L : Finset (Probe ι))
    (ha : 0 ≤ α) (hr : 0 < ρ) :
    ∀ᶠ y : ℝ in atTop, ∀ n ∈ survivors P ν t L y B α ρ, ∀ f ∈ basic B L,
      |test (label P t y f) n / S y^2 - target ν t α f| ≤ 2*ρ := by
  have hh (f : ι × Cell → ℝ) : ∀ᶠ y : ℝ in atTop, f ∈ signed B L →
      ∀ n ∈ survivors P ν t L y B α ρ,
        test (label P t y f) n / S y^2 ≤ target ν t α f + 2*ρ := by
    filter_upwards [eventually_gt_atTop 1,(h.means P ν ha f).eventually
        (gt_mem_nhds (lt_add_of_pos_right (target ν t α f) hr))] with y hy ht hf n hn
    have H := (mem_filter.mp hn).2 _ (mem_image_of_mem (label P t y) hf)
    have hs := sq_pos_of_pos (S_pos hy)
    exact (div_le_div_of_nonneg_right H.le hs.le).trans (by
      rw [add_div,mul_div_cancel_right₀ _ hs.ne']
      linarith)
  filter_upwards [(eventually_all_finset (signed B L)).mpr (fun f _ ↦ hh f)]
    with y H n hn f hf
  have hp := H f (mem_union_left _ hf) (mem_union_left _ hf) n hn
  have hneg : -f ∈ signed B L := mem_union_right _ (mem_image_of_mem _ hf)
  have hm := H (-f) hneg hneg n hn
  have he : label P t y (-f) = -label P t y f := by
    funext p
    simp [label,← sum_neg_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    split <;> simp
  rw [he] at hm
  simp only [test,target,Pi.neg_apply,sum_neg_distrib,mul_neg,neg_div] at hm hp ⊢
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end
end ConductorCutoffs.Cells
