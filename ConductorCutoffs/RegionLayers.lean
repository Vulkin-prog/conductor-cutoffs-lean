module

public import ConductorCutoffs.LayerMean
public import FreeNumerator.Bisection

/-! # Exact rectangle layers in an arbitrary monotone region

At the last level each cell contains at most one integer. Restrict its
partner interval by the same height condition. In particular there is
no error term coming from the last cells.
-/

namespace ConductorCutoffs.Layers
open Finset FreeNumerator FreeNumerator.Conduct FreeNumerator.Mesh FreeNumerator.Tree
open scoped Classical

@[expose] public section
noncomputable section

variable {M N Q : ℝ} {u : Region} {i j : ℕ}

def lastI (M : ℝ) (I J : Finset ℕ) (h : ℕ → ℝ) (i j : ℕ) :=
  (restI M I h i j).filter fun n ↦ ∀ m ∈ bandJ M J i j, (m:ℝ) ≤ h n

theorem last_piece (hi : M ≤ (2:ℝ)^i) (β : ℕ → ℂ) (I J : Finset ℕ) (h : ℕ → ℝ)
    (g : ℕ → ℕ → ℂ) (j : ℕ) :
    Mesh.piece M β I J h g i j =
      rectangle β (lastI M I J h i j) (bandJ M J i j) g := by
  rw [Mesh.piece,domain,rectangle,lastI,sum_filter]
  refine sum_congr rfl fun n _ ↦ ?_
  split
  next hh =>
    have he : front (bandJ M J i j) (h n) = bandJ M J i j := filter_true_of_mem hh
    rw [he]
  next hh =>
    push Not at hh
    obtain ⟨m,hm,hl⟩ := hh
    have he : front (bandJ M J i j) (h n) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun k hk ↦ ?_
      obtain ⟨hk,hh⟩ := mem_filter.mp hk
      have he := Tree.single hi (mem_inter.mp hk).2 (mem_inter.mp hm).2
      exact hl.not_ge (he ▸ hh)
    rw [he,sum_empty,mul_zero]

theorem base (h : Region.Ok u M N Q) :
    Layer M N Q {0} (fun q (_ : ℕ) ↦ baseI M (u.I q) (u.h q)) (fun q _ ↦ u.J q) := by
  refine ⟨⟨fun q hq _ _ ↦ base_segment (h.steady q hq) (h.first q hq) M,?_⟩,
    fun q hq _ _ ↦ (h.second q hq).sub,?_⟩
  · intro _ _ b hb c hc _ _ _
    exact (mem_singleton.mp hb).trans (mem_singleton.mp hc).symm
  · intro q _ i hi j hj hne
    exact (hne ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)).elim

theorem middle (h : Region.Ok u M N Q) (hm : 0 ≤ M) (i : ℕ) :
    Layer M N Q (axis i) (fun q ↦ stepI M (u.I q) (u.h q) i)
      (fun q ↦ stepJ M (u.J q) i) := by
  refine ⟨⟨fun q hq _ _ ↦ band_segment (h.steady q hq) (h.first q hq) _ _,?_⟩,
    fun q hq _ _ ↦ (bandJ_segment (h.second q hq) ..).sub,?_⟩
  · intro q _ j _ k _ n hn hn'
    exact rest_unique hm (step_sub hm hn) (step_sub hm hn')
  · intro q _ j _ k _ hjk
    exact (Tree.disjoint hm _ (by omega : 2*j ≠ 2*k)).mono
      (inter_subset_right ..) (inter_subset_right ..)

theorem last (h : Region.Ok u M N Q) (hm : 0 ≤ M) (i : ℕ) :
    Layer M N Q (axis i) (fun q ↦ lastI M (u.I q) (u.J q) (u.h q) i)
      (fun q ↦ bandJ M (u.J q) i) := by
  refine ⟨⟨?_,?_⟩,fun q hq _ _ ↦ (bandJ_segment (h.second q hq) ..).sub,?_⟩
  · intro q hq j _
    refine Segment.by_height (P := fun x ↦ ∀ m ∈ bandJ M (u.J q) i j, (m:ℝ) ≤ x)
      (h.steady q hq) (band_segment (h.steady q hq) (h.first q hq) _ _) ?_
    exact fun _ _ _ ha _ hl _ m hh ↦ (ha m hh).trans hl
  · intro q _ j _ k _ n hn hn'
    exact rest_unique hm (mem_filter.mp hn).1 (mem_filter.mp hn').1
  · intro q _ j _ k _ hjk
    exact (Tree.disjoint hm _ hjk).mono (inter_subset_right ..) (inter_subset_right ..)

end
end
end ConductorCutoffs.Layers
