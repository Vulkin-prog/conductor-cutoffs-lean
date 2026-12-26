module

public import ConductorCutoffs.OffDiagonal

/-! # Weighted costs of reduced nontrivial ratios on arbitrary index sets -/

namespace ConductorCutoffs
open Finset

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → ℕ}
    {A : Finset ℚ} {D : ℝ} {N : ℕ}

def offPairs (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  (univ : Finset (ι × ι)).filter (fun p ↦ p.1 ≠ p.2)

/-- The factor cost can be any nonnegative weight. Comparable sizes of
the original integers are unnecessary for this estimate. -/
theorem RatioBound.indexed_codes (h : RatioBound A D) (hi : Function.Injective V)
    (hs : ∀ i, (V i : ℚ) ∈ A) (hb : ∀ i, V i ≤ N)
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ p ∈ offPairs ι, f (topPart (V p.1) (V p.2)) * f (topPart (V p.2) (V p.1)) ≤
      D * (∑ i ∈ Icc 1 N, f i)^2 := by
  let g (t : ι × ι) := ((V t.1 : ℚ), (V t.2 : ℚ))
  have hg : Set.InjOn g ↑(offPairs ι) := by
    intro t _ u _ e
    exact Prod.ext (hi (Nat.cast_injective (congrArg Prod.fst e)))
      (hi (Nat.cast_injective (congrArg Prod.snd e)))
  have hp (i) : 0 < V i := by exact_mod_cast h.pos _ (hs i)
  have ht (i j) : topPart (V i) (V j) ∈ Icc 1 N := by
    apply mem_Icc.mpr
    refine ⟨top_pos (h.pos _ (hs i)) (h.pos _ (hs j)), ?_⟩
    rw [top_nat (hp i) (hp j)]
    exact (Nat.div_le_self _ _).trans (hb i)
  have hm : (offPairs ι).image g ⊆ offDiagPairs A A := by
    intro t ht'
    obtain ⟨p,hp',rfl⟩ := mem_image.mp ht'
    exact mem_offDiagPairs.mpr ⟨⟨hs _,hs _⟩,fun e ↦
      (mem_filter.mp hp').2 (hi (Nat.cast_injective e))⟩
  have hc : ∀ p ∈ (offPairs ι).image g, code p ∈ Icc 1 N ×ˢ Icc 1 N := by
    intro t ht'
    obtain ⟨p,_,rfl⟩ := mem_image.mp ht'
    exact mem_product.mpr ⟨ht p.1 p.2,ht p.2 p.1⟩
  have he := h.weighted_codes hm _ hc (fun b ↦ f b.1 * f b.2)
    (fun _ _ ↦ mul_nonneg (hf _) (hf _))
  rw [sum_image hg, sum_product] at he
  rw [sq, sum_mul_sum]
  exact he

end
end
end ConductorCutoffs
