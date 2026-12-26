module

public import ConductorCutoffs.RegionLayers

/-! # Summing the rectangle layers and restoring the original region -/

namespace ConductorCutoffs
open Finset FreeNumerator FreeNumerator.Conduct FreeNumerator.Mesh FreeNumerator.Tree
open scoped Classical

@[expose] public section
noncomputable section

def discrepancy (z : Data) (u : Region) (F D : ℝ) (q : ℕ) :=
  Csum z u F q - Hsum z u D q

def scaled (z : Data) (u : Region) (F D : ℝ) (q : ℕ) :=
  (q:ℂ) * discrepancy z u F D q

namespace Layers
variable {X M N Q F D Z A : ℝ} {w : ℕ → ℝ} {u : Region} {z : Data} {i j : ℕ}

def first (M : ℝ) (z : Data) (u : Region) (F D : ℝ) :=
  Proj.assembled z F D {0} (fun q (_ : ℕ) ↦ baseI M (u.I q) (u.h q))
    (fun q _ ↦ u.J q)

def slice (M : ℝ) (z : Data) (u : Region) (F D : ℝ) (j : ℕ) :=
  Proj.assembled z F D (axis j) (fun q ↦ stepI M (u.I q) (u.h q) j)
    (fun q ↦ stepJ M (u.J q) j)

def finalCells (M : ℝ) (z : Data) (u : Region) (F D : ℝ) (i : ℕ) :=
  Proj.assembled z F D (axis i) (fun q ↦ lastI M (u.I q) (u.J q) (u.h q) i)
    (fun q ↦ bandJ M (u.J q) i)

def terms (M : ℝ) (z : Data) (u : Region) (F D : ℝ) (i j : ℕ) :=
  if j < i then slice M z u F D j
  else if j = i then first M z u F D else finalCells M z u F D i

theorem difference (z : Data) (u : Region) (F D : ℝ) (q : ℕ) :
    discrepancy z u F D q =
      domain z.β (u.I q) (u.J q) (u.h q)
        (fun m n ↦ z.α q m * Proj.kernelQ q (z.c q) F D m n) := by
  simp only [discrepancy,Csum,Hsum,domain,Proj.kernelQ,mul_sub,sum_sub_distrib]

theorem decomposition (hm : 0 ≤ M) (hi : M ≤ (2:ℝ)^i)
    (hu : Region.Ok u M N Q) {q : ℕ} (hq : q ∈ box Q) (z : Data) (F D : ℝ) :
    scaled z u F D q = ∑ j ∈ range (i+2), terms M z u F D i j q := by
  have he : ∑ j ∈ range i, terms M z u F D i j q =
      ∑ j ∈ range i, slice M z u F D j q := sum_congr rfl fun _ hj ↦
    by rw [terms,ite_eq_left (mem_range.mp hj)]
  rw [sum_range_succ,sum_range_succ,he]
  have h1 : terms M z u F D i i = first M z u F D := by simp [terms]
  have h2 : terms M z u F D i (i+1) = finalCells M z u F D i := by simp [terms]
  rw [h1,h2,add_comm _ (first ..),scaled,difference,
    split_domain hm (hu.second q hq) _ _ _ _ i, mul_add,mul_add,mul_sum]
  simp only [first,slice,finalCells,Proj.assembled,Proj.rectangles,sum_singleton,
    Mesh.layer,Mesh.step,Mesh.fringe,last_piece hi]

theorem mean (p : Logs X Z) (b : Parameters X M N Q F D) (hu : Region.Ok u M N Q)
    (hw : ∀ q ∈ box Q, 0 ≤ w q) (ha : 0 ≤ A) (hf : Proj.LayerBound M N Q F D Z A z w j) :
    squareSum Q w (scaled z u F D) ≤ bound X Q Z A (2+j) := by
  obtain ⟨i,hi,hl⟩ := Sieve.tree_height b.m b.mx
  have hc : ((range (i+2)).card:ℝ) ≤ Z := by
    rw [card_range,Nat.cast_add,Nat.cast_ofNat]
    linarith [p.log,p.one]
  refine squareSum_add p b.qp.le hw ha hc (terms M z u F D i)
    (fun _ hq ↦ decomposition b.mp.le hi hu hq z F D) ?_
  intro l _
  rw [terms,← b.x]
  split
  · exact hf _ _ _ (middle hu b.mp.le l)
  split
  · exact hf _ _ _ (base hu)
  · exact hf _ _ _ (last hu b.mp.le i)

end Layers

end
end
end ConductorCutoffs
