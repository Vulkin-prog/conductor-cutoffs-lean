module

public import ConductorCutoffs.OffDiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The height threshold count from Theorem 9.1

The common-neighbor cover works also on the diagonal. Applying the
fourth-moment estimate on a singleton handles each diagonal term.
-/

namespace ConductorCutoffs
open Real Finset

@[expose] public section
noncomputable section

variable {A I J : Finset ℚ} {D K : ℝ}

theorem split_diagonal (I J : Finset ℚ) (f : ℚ × ℚ → ℝ) :
    ∑ p ∈ I ×ˢ J, f p = (∑ p ∈ offDiagPairs I J, f p) + ∑ u ∈ I ∩ J, f (u,u) := by
  rw [← sum_filter_add_sum_filter_not (I ×ˢ J) (fun p ↦ p.1 ≠ p.2)]
  unfold offDiagPairs
  congr 1
  refine sum_bij' (fun p _ ↦ p.1) (fun u _ ↦ (u,u)) ?_ ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ ?_)
  · rintro ⟨u,v⟩ hp
    simp only [mem_filter, mem_product, not_not] at hp
    exact mem_inter.mpr ⟨hp.1.1,hp.2.symm ▸ hp.1.2⟩
  · intro u hu
    exact mem_filter.mpr ⟨mem_product.mpr (mem_inter.mp hu),not_not.mpr rfl⟩
  · rintro ⟨u,v⟩ hp
    exact Prod.ext rfl (not_not.mp (mem_filter.mp hp).2)
  · rename_i p hp
    exact congrArg f (show p = (p.1,p.1) from Prod.ext rfl (not_not.mp (mem_filter.mp hp).2).symm)

theorem cost_diagonal {u : ℚ} (hu : 0 < u) (K : ℝ) : costAt K (u,u) = pairCost K 1 1 := by
  simp [costAt, code, topPart, div_self hu.ne']

theorem diag_fourth (hk : 0 ≤ K) (hp : ∀ u ∈ J, 0 < u) :
    (∑ u ∈ J, costAt K (u,u)) ^ 4 ≤ (J.card : ℝ)^6 * (fourthConstant * K^6) := by
  have hh : pairCost K 1 1 ^ 4 ≤ fourthConstant * K ^ 6 := by
    simpa using pairCost_fourth hk {1} {1}
  have hj : (J.card : ℝ)^4 ≤ (J.card : ℝ)^6 := by
    rcases Nat.eq_zero_or_pos J.card with he|he
    · simp [he]
    exact pow_le_pow_right₀ (by exact_mod_cast he) (by decide)
  rw [sum_congr rfl (fun u hu ↦ cost_diagonal (hp u hu) K), sum_const, nsmul_eq_mul, mul_pow]
  exact mul_le_mul hj hh (by positivity) (by positivity)

theorem RatioBound.off_sum_fourth (h : RatioBound A D) (hs : J ⊆ A) (hk : 0 ≤ K) :
    (∑ p ∈ offDiagPairs J J, costAt K p) ^ 4 ≤
      (J.card : ℝ)^6 * (D * (fourthConstant * K^6)) := by
  have h1 := sum_four_le (offDiagPairs J J) (costAt K)
  have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (offDiag_card J J) 3
  have h3 := h.fourth_offDiag (offDiag_subset hs hs) hk
  exact h1.trans ((mul_le_mul h2 h3 (sum_nonneg fun _ _ ↦ by positivity)
    (by positivity)).trans_eq (by ring))

theorem RatioBound.cost_fourth (h : RatioBound A D) (hs : J ⊆ A) (hk : 0 ≤ K) :
    (∑ u ∈ J, ∑ w ∈ J, pairCost K (topPart u w) (topPart w u))^4 ≤
      16 * fourthConstant * D * (J.card : ℝ)^6 * K^6 := by
  change (∑ u ∈ J, ∑ w ∈ J, costAt K (u,w))^4 ≤ _
  rw [← sum_product J J (costAt K), split_diagonal, inter_self]
  refine (sum_pow_four_le _ _).trans ?_
  have h1 := h.off_sum_fourth hs hk
  have h2 := diag_fourth hk (fun u hu ↦ h.pos u (hs hu))
  have h3 := le_mul_of_one_le_left ((by positivity :
    (0 : ℝ) ≤ (∑ u ∈ J, costAt K (u,u))^4).trans h2) h.one
  linarith only [h1,h2,h3]

theorem edges_nonneg (I J : Finset ℚ) (K : ℝ) : 0 ≤ edges I J (nearAt K) :=
  sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- This eighth-power form is valid for real height thresholds, even below one. -/
theorem RatioBound.threshold (h : RatioBound A D) (hi : I ⊆ A) (hj : J ⊆ A) (hk : 0 ≤ K) :
    edges I J (nearAt K) ^ 8 ≤
      16 * fourthConstant * D ^ 3 * (I.card : ℝ)^4 * (J.card : ℝ)^6 * K^6 := by
  have hh : edges I J (nearAt K) ^ 2 ≤ ((I.card : ℝ) * √D) *
      ∑ u ∈ J, ∑ w ∈ J, pairCost K (topPart u w) (topPart w u) := by
    rw [mul_assoc]
    refine (second_moment I J (nearAt K)).trans
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun u hu ↦ ?_
    rw [mul_sum]
    exact sum_le_sum fun w hw ↦ h.neighbors hi hk (h.pos _ (hj hu)) (h.pos _ (hj hw))
  rw [show 8 = 2*4 by rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) hh 4).trans ?_
  rw [mul_pow, mul_pow, show (√D)^4 = D^2 by rw [show 4 = 2*2 by rfl, pow_mul, sq_sqrt h.positive.le]]
  exact (mul_le_mul_of_nonneg_left (h.cost_fourth hj hk) (by positivity)).trans_eq (by ring)

end
end
end ConductorCutoffs
