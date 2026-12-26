module

public import ConductorCutoffs.EmpiricalProbes
public import ConductorCutoffs.ProfileMeshTests

/-! # Logarithmic tiles and a simultaneous resonator window -/

namespace ConductorCutoffs.Cells
open Real Finset Filter MeasureTheory Primes Profiles
open scoped ENNReal NNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} {P : Classes ι} {ν ξ : Profile ι} {y B ε δ η α θ : ℝ} {m n p : ℕ}
variable {t : Finset Cell} {k l : ι × Cell} {f : ι × Cell → ℝ}
open Resonator
variable [Fintype ι]

def tiles (t : Finset Cell) : Finset (ι × Cell) := univ ×ˢ t

def pr (P : Classes ι) (y : ℝ) (k : ι × Cell) := k.2.window (P.primes k.1) y

def pool (P : Classes ι) (t : Finset Cell) (y : ℝ) := (tiles t).biUnion (pr P y)

def label (P : Classes ι) (t : Finset Cell) (y : ℝ) (f : ι × Cell → ℝ) (p : ℕ) :=
  ∑ k ∈ tiles t, if p ∈ pr P y k then f k else 0

def input (P : Classes ι) (k : ι × Cell) := P.b k.1*k.2.width

def amount (ν : Profile ι) (k : ι × Cell) := (ν k.1 : Measure Ray).real k.2.region

def level (P : Classes ι) (ν : Profile ι) (α : ℝ) (k : ι × Cell) :=
  √(α*amount ν k/input P k)

def height (P : Classes ι) (ν : Profile ι) (t : Finset Cell) (α : ℝ) :=
  ∑ k ∈ tiles t, level P ν α k

def amp (P : Classes ι) (ν : Profile ι) (t : Finset Cell) (α y : ℝ) (p : ℕ) :=
  label P t y (level P ν α) p * S y / √(p:ℝ)

omit [Fintype ι] in
theorem input_pos (P : Classes ι) (k : ι × Cell) : 0 < input P k :=
  mul_pos (P.pos _) k.2.width_pos

omit [Fintype ι] in
theorem amount_nn (ν : Profile ι) (k : ι × Cell) : 0 ≤ amount ν k :=
  measureReal_nonneg

omit [Fintype ι] in
theorem level_nn (P : Classes ι) (ν : Profile ι) (α : ℝ) (k : ι × Cell) :
    0 ≤ level P ν α k := sqrt_nonneg _

theorem mem_tiles : k ∈ tiles t ↔ k.2 ∈ t := by simp [tiles]

theorem Mesh.apart (h : Mesh B δ t) (P : Classes ι) (hy : 1 < y) :
    (↑(tiles (ι := ι) t) : Set (ι × Cell)).PairwiseDisjoint (pr P y) := by
  intro k hk l hl hne
  refine disjoint_left.mpr fun p hp hq ↦ ?_
  have hp' := zero_lt_one.trans hy
  by_cases e : k.1 = l.1
  · have e' : k.2 ≠ l.2 := fun hh ↦ hne (Prod.ext e hh)
    have ha := point_mem hy hp
    have hb := point_mem hy hq
    rcases h.sep k.2 (mem_tiles.mp hk) l.2 (mem_tiles.mp hl) e' with he|he
    · exact hb.1.not_ge (ha.2.trans he)
    exact ha.1.not_ge (hb.2.trans he)
  exact Set.disjoint_left.mp (P.disjoint e) ((mem_window hp').mp hp).2.2
    ((mem_window hp').mp hq).2.2

theorem Mesh.label_eq (h : Mesh B δ t) (hy : 1 < y) (hk : k ∈ tiles t) (hp : p ∈ pr P y k)
    (f : ι × Cell → ℝ) : label P t y f p = f k := by
  unfold label
  rw [sum_eq_single_of_mem k hk,ite_eq_left hp]
  exact fun l hl hne ↦ ite_eq_right (fun hq ↦ disjoint_left.mp (h.apart P hy hl hk hne) hq hp)

theorem Mesh.window (h : Mesh B δ t) (P : Classes ι) (ν : Profile ι) (α : ℝ) (hy : 1 < y) :
    Window P y B (height P ν t α) (pool P t y) (amp P ν t α y) := by
  have hp := zero_lt_one.trans hy
  have hs := S_pos hy
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro p h₀
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp h₀
    exact P.prime _ _ ((mem_window hp).mp hk).2.2
  · intro p h₀
    obtain ⟨k,hk,h₁⟩ := mem_biUnion.mp h₀
    rw [amp,h.label_eq hy hk h₁]
    exact div_nonneg (mul_nonneg (level_nn ..) hs.le) (sqrt_nonneg _)
  · intro p h₀
    obtain ⟨k,hk,h₁⟩ := mem_biUnion.mp h₀
    exact (show y ≤ y^k.2.a by simpa using rpow_le_rpow_of_exponent_le hy.le k.2.one).trans_lt ((mem_window hp).mp h₁).1
  · intro p h₀
    obtain ⟨k,hk,h₁⟩ := mem_biUnion.mp h₀
    exact ((mem_window hp).mp h₁).2.1.trans
      (rpow_le_rpow_of_exponent_le hy.le (h.high _ (mem_tiles.mp hk)))
  · intro p h₀
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp h₀
    exact ⟨k.1,((mem_window hp).mp hk).2.2⟩
  intro p h₀
  obtain ⟨k,hk,h₁⟩ := mem_biUnion.mp h₀
  have hpp := (rpow_pos_of_pos hp k.2.a).trans ((mem_window hp).mp h₁).1
  rw [amp,h.label_eq hy hk h₁,div_mul_cancel₀ _ (sqrt_pos_of_pos hpp).ne']
  exact mul_le_mul_of_nonneg_right (single_le_sum (f := level P ν α)
    (fun _ _ ↦ level_nn ..) hk) hs.le

end
end
end ConductorCutoffs.Cells
