module

public import ConductorCutoffs.SideBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The common-neighbor bound for positive rational indices -/

namespace ConductorCutoffs
open Real Finset

@[expose] public section
noncomputable section

/-- Count a finite cover, allowing arbitrary overlap. -/
theorem card_of_cover {ι κ : Type*} (T : Finset ι) (I : Finset κ)
    (P : κ → ι → Prop) (b : κ → ℝ)
    (hc : ∀ i ∈ T, ∃ k ∈ I, P k i)
    (hb : ∀ k ∈ I, ∀ U ⊆ T, (∀ i ∈ U, P k i) → (U.card : ℝ) ≤ b k) :
    (T.card : ℝ) ≤ ∑ k ∈ I, b k := by
  classical
  let f (k : κ) := T.filter (P k)
  have he : T ⊆ I.biUnion f := by
    intro i hi
    obtain ⟨k,hk,hp⟩ := hc i hi
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hi,hp⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card he).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  exact sum_le_sum fun k hk ↦ hb k hk (f k) (filter_subset _ _) fun _ h ↦ (mem_filter.mp h).2

variable {A I : Finset ℚ} {D K : ℝ} {u w : ℚ}

/-- The diagonal is omitted throughout the threshold count. -/
abbrev nearAt (K : ℝ) (v u : ℚ) : Prop := v ≠ u ∧ (height v u : ℝ) ≤ K

theorem RatioBound.neighbors (h : RatioBound A D) (hs : I ⊆ A)
    (hk : 0 ≤ K) (hu : 0 < u) (hw : 0 < w) :
    common I (nearAt K) u w ≤ √D * pairCost K (topPart u w) (topPart w u) := by
  let m := topPart u w
  let n := topPart w u
  let T := I.filter fun v ↦ nearAt K v u ∧ nearAt K v w
  let S := factors K m ×ˢ factors K n
  let L (x : (ℕ × ℕ) × (ℕ × ℕ)) := side K x.1.1 x.2.1
  let R (x : (ℕ × ℕ) × (ℕ × ℕ)) := side K x.1.2 x.2.2
  let t (x : (ℕ × ℕ) × (ℕ × ℕ)) := gridPoint u x.2.1 x.1.2
  let b x := L x + R x + √D * (L x * R x) ^ (3/4 : ℝ)
  have hc : (T.card : ℝ) ≤ ∑ x ∈ S, b x := by
    apply card_of_cover T S (fun x ↦ InRectangle (t x) (L x) (R x)) b
    · intro v hv
      obtain ⟨hi,h1,h2⟩ := mem_filter.mp hv
      obtain ⟨p,hp,q,hq,he⟩ := pair_cover hu (h.pos _ (hs hi)) hw h1.2 h2.2
      exact ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,he⟩
    · rintro ⟨p,q⟩ hpq U hU hbox
      obtain ⟨hp,hq⟩ := mem_product.mp hpq
      have hh := (factors_pos hp).2
      have hh' := (factors_pos hq).1
      have ht : 0 < t (p,q) := by
        dsimp only [t, gridPoint]
        positivity
      exact h.one_center ht (side_nonneg hk _ _) (side_nonneg hk _ _) U
        (fun _ hu' ↦ hs (mem_filter.mp (hU hu')).1) hbox
  change (T.card : ℝ) ≤ √D * pairCost K m n
  apply hc.trans
  dsimp only [S, b, L, R]
  rw [sum_product]
  simp only [sum_add_distrib, ← mul_sum]
  have hg := one_le_sqrt.mpr h.one
  have he : 0 ≤ K * shortWeight K m * shortWeight K n :=
    mul_nonneg (mul_nonneg hk (shortWeight_nonneg _ _)) (shortWeight_nonneg _ _)
  have ha := (sum_horizontal hk m n).trans (le_mul_of_one_le_left he hg)
  have hd := (sum_vertical hk m n).trans (le_mul_of_one_le_left he hg)
  have hf := mul_le_mul_of_nonneg_left (sum_nonlinear hk m n) (sqrt_nonneg D)
  unfold pairCost
  linarith only [ha, hd, hf]

end
end
end ConductorCutoffs
