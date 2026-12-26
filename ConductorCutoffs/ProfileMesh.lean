module

public import ConductorCutoffs.ProfileProbes

/-! # Separate intervals for empirical counts and for the target measure -/

namespace ConductorCutoffs.Cells
open Real Finset Filter MeasureTheory Primes Profiles
open scoped ENNReal NNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

structure Cell where
  a : ℝ
  b : ℝ
  one : 1 ≤ a
  strict : a < b

def Cell.left (i : Cell) : Ray := ⟨i.a,i.one⟩

def Cell.region (i : Cell) := {x : Ray | i.a ≤ u x ∧ u x < i.b}

def Cell.window (i : Cell) (P : Set ℕ) (y : ℝ) := Primes.window P y i.a i.b

def cut (B : ℝ) := {x : Ray | u x < B}

theorem cut_meas (B : ℝ) : MeasurableSet (cut B) :=
  measurableSet_lt u_meas measurable_const

theorem Cell.meas (i : Cell) : MeasurableSet i.region :=
  (measurableSet_le measurable_const u_meas).inter (measurableSet_lt u_meas measurable_const)

def Cell.separate (i j : Cell) := i.b ≤ j.a ∨ j.b ≤ i.a

structure Mesh (B δ : ℝ) (t : Finset Cell) : Prop where
  high : ∀ i ∈ t, i.b ≤ B
  small : ∀ i ∈ t, i.b-i.a ≤ δ
  sep : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → i.separate j
  cover : ∀ x ∈ cut B, ∃ i ∈ t, x ∈ i.region

variable {B δ ε : ℝ} {t : Finset Cell}

theorem Mesh.union (h : Mesh B δ t) : (⋃ i ∈ t, i.region) = cut B := by
  ext x
  rw [Set.mem_iUnion₂]
  refine ⟨fun ⟨i,hi,hx⟩ ↦ hx.2.trans_le (h.high i hi),?_⟩
  intro hx
  obtain ⟨i,hi,hx⟩ := h.cover x hx
  exact ⟨i,hi,hx⟩

theorem Mesh.disjoint (h : Mesh B δ t) : (t : Set Cell).PairwiseDisjoint Cell.region := by
  intro i hi j hj hij
  refine Set.disjoint_left.mpr fun x hx hx' ↦ ?_
  rcases h.sep i hi j hj hij with he|he
  · exact hx.2.not_ge (he.trans hx'.1)
  exact hx'.2.not_ge (he.trans hx.1)

theorem Mesh.empty (δ : ℝ) : Mesh 1 δ ∅ := by
  refine ⟨by simp,by simp,by simp,fun x hx ↦ ?_⟩
  exact False.elim ((u_ge x).not_gt hx)

theorem Mesh.extend (h : Mesh B δ t) (hB : 1 ≤ B) {C : ℝ} (hc : B < C) (hδ : C-B ≤ δ) :
    Mesh C δ (insert ⟨B,C,hB,hc⟩ t) := by
  let k : Cell := ⟨B,C,hB,hc⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact le_rfl
    exact (h.high i hi).trans hc.le
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact hδ
    exact h.small i hi
  · intro i hi j hj he
    rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with rfl|hj
    · exact (he rfl).elim
    · exact Or.inr (h.high j hj)
    · exact Or.inl (h.high i hi)
    exact h.sep i hi j hj he
  intro x hx
  rcases lt_or_ge (u x) B with hu|hu
  · obtain ⟨i,hi,hu⟩ := h.cover x hu
    exact ⟨i,mem_insert_of_mem hi,hu⟩
  exact ⟨k,mem_insert_self ..,hu,hx⟩

theorem mesh_exists (hB : 1 ≤ B) (hd : 0 < δ) : ∃ t, Mesh B δ t := by
  suffices hh : ∀ n : ℕ, ∀ C : ℝ, 1 ≤ C → C ≤ 1 + n*δ → ∃ t, Mesh C δ t by
    obtain ⟨n,hn⟩ := exists_nat_gt ((B-1)/δ)
    exact hh n B hB (by linarith [(div_lt_iff₀ hd).mp hn])
  intro n
  induction n with
  | zero =>
    intro C hc hu
    have : C = 1 := by push_cast at hu; linarith
    subst C
    exact ⟨_,Mesh.empty δ⟩
  | succ n ih =>
    intro C hc hu
    push_cast at hu
    rcases hc.eq_or_lt with rfl|hc
    · exact ⟨_,Mesh.empty δ⟩
    obtain ⟨t,ht⟩ := ih (max 1 (C-δ)) (le_max_left ..) (max_le
      (le_add_of_nonneg_right (by positivity)) (by linarith))
    exact ⟨_,ht.extend (le_max_left ..) (max_lt hc (sub_lt_self _ hd))
      (by linarith [le_max_right (1:ℝ) (C-δ)])⟩

theorem Mesh.integral (h : Mesh B δ t) {μ : Measure Ray} {f : Ray → ℝ}
    (hi : Integrable f μ) :
    (∫ x in cut B, f x ∂μ) = ∑ i ∈ t, ∫ x in i.region, f x ∂μ := by
  rw [← h.union]
  exact integral_biUnion_finset t (fun i _ ↦ i.meas) h.disjoint (fun _ _ ↦ hi.integrableOn)

end
end
end ConductorCutoffs.Cells
