module

public import ConductorCutoffs.FourthMoment
public import ConductorCutoffs.Neighbors
import Mathlib.Tactic.Positivity

/-! # Reindexing the off-diagonal by reduced positive ratios -/

namespace ConductorCutoffs
open Real Finset

@[expose] public section
noncomputable section

def offDiagPairs (I J : Finset ℚ) := (I ×ˢ J).filter (fun p ↦ p.1 ≠ p.2)

def code (p : ℚ × ℚ) : ℕ × ℕ := (topPart p.1 p.2, topPart p.2 p.1)

theorem mem_offDiagPairs {I J : Finset ℚ} {p : ℚ × ℚ} :
    p ∈ offDiagPairs I J ↔ (p.1 ∈ I ∧ p.2 ∈ J) ∧ p.1 ≠ p.2 := by
  simp only [offDiagPairs, mem_filter, mem_product]

variable {A I J : Finset ℚ} {D K : ℝ} {S : Finset (ℚ × ℚ)}

theorem RatioBound.code_fiber (h : RatioBound A D) (hs : S ⊆ offDiagPairs A A)
    (b : ℕ × ℕ) : ((S.filter (fun p ↦ code p = b)).card : ℝ) ≤ D := by
  let T := S.filter fun p ↦ code p = b
  let z : ℚ := b.1 / b.2
  have he (p) (hp : p ∈ T) : p ∈ ratioFiber A z ∧ z ≠ 1 ∧ 0 < z := by
    obtain ⟨hp',hb⟩ := mem_filter.mp hp
    obtain ⟨⟨h1,h2⟩,hne⟩ := mem_offDiagPairs.mp (hs hp')
    have h1' := h.pos _ h1
    have h2' := h.pos _ h2
    have hz : z = p.1 / p.2 := by
      unfold z
      rw [← hb]
      exact top_ratio h1' h2'
    exact ⟨mem_ratioFiber.mpr ⟨⟨h1,h2⟩,hz.symm⟩, hz ▸ div_ne_one_of_ne hne, hz ▸ div_pos h1' h2'⟩
  rcases T.eq_empty_or_nonempty with hem | ⟨p,hp⟩
  · change (T.card : ℝ) ≤ D
    rw [hem, card_empty, Nat.cast_zero]
    exact h.positive.le
  · exact (Nat.cast_le.mpr (card_le_card (show T ⊆ ratioFiber A z from
      fun x hx ↦ (he x hx).1))).trans (h.fiber z (he p hp).2.2 (he p hp).2.1)

/-- The target set of numerator-denominator pairs may contain arbitrary
extra points, even when they fail to be coprime. -/
theorem RatioBound.weighted_codes (h : RatioBound A D) (hs : S ⊆ offDiagPairs A A)
    (U : Finset (ℕ × ℕ)) (hu : ∀ p ∈ S, code p ∈ U)
    (f : ℕ × ℕ → ℝ) (hf : ∀ p ∈ U, 0 ≤ f p) :
    ∑ p ∈ S, f (code p) ≤ D * ∑ b ∈ U, f b := by
  rw [mul_sum]
  exact sum_by_fibers_le S U code f hu hf (fun _ ↦ D) (fun b _ ↦ h.code_fiber hs b)

theorem offDiag_subset (hi : I ⊆ A) (hj : J ⊆ A) : offDiagPairs I J ⊆ offDiagPairs A A :=
  filter_subset_filter _ (product_subset_product hi hj)

theorem offDiag_card (I J : Finset ℚ) : ((offDiagPairs I J).card : ℝ) ≤ I.card * (J.card : ℝ) := by
  rw [← Nat.cast_mul, ← card_product]
  exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))

def costAt (K : ℝ) (p : ℚ × ℚ) := pairCost K (code p).1 (code p).2

theorem RatioBound.fourth_offDiag (h : RatioBound A D) (hs : S ⊆ offDiagPairs A A)
    (hk : 0 ≤ K) :
    ∑ p ∈ S, costAt K p ^ 4 ≤ D * (fourthConstant * K ^ 6) := by
  let T := S.image (fun p ↦ (code p).1)
  let U := S.image (fun p ↦ (code p).2)
  have he (p) (hp : p ∈ S) : code p ∈ T ×ˢ U :=
    mem_product.mpr ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hp⟩
  refine (h.weighted_codes hs _ he (fun z ↦ pairCost K z.1 z.2 ^ 4)
    (fun _ _ ↦ by positivity)).trans ?_
  rw [sum_product]
  exact mul_le_mul_of_nonneg_left (pairCost_fourth hk T U) h.positive.le

/-- Hölder in degree four by two applications of Cauchy. -/
theorem sum_four_le {ι : Type*} (T : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ T, f i) ^ 4 ≤ (T.card : ℝ) ^ 3 * ∑ i ∈ T, f i ^ 4 := by
  have h1 : (∑ i ∈ T, f i) ^ 2 ≤ (T.card : ℝ) * ∑ i ∈ T, f i ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq T (fun _ ↦ (1:ℝ)) f
  have h2 : (∑ i ∈ T, f i ^ 2) ^ 2 ≤ (T.card : ℝ) * ∑ i ∈ T, f i ^ 4 := by
    have hh := sum_mul_sq_le_sq_mul_sq T (fun _ ↦ (1:ℝ)) (fun i ↦ f i ^ 2)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hh
    refine hh.trans_eq (congrArg (fun z : ℝ ↦ (T.card : ℝ) * z) ?_)
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [show 4 = 2*2 by rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h1 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq (by ring)

end
end
end ConductorCutoffs
