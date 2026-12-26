module

public import ConductorCutoffs.PairCover
import Mathlib.Tactic.Positivity

/-! # Two one-variable divisor weights in the common-neighbor bound -/

namespace ConductorCutoffs
open Real Finset

@[expose] public section
noncomputable section

/-- Symmetric truncation of `F_K`. Both factors in a pair box are at most `K`. -/
def shortWeight (K : ℝ) (A : ℕ) := ∑ p ∈ factors K A, (√(p.1 : ℝ))⁻¹

def divisorCount (A : ℕ) : ℝ := A.divisors.card

def tailWeight (A : ℕ) := divisorCount A / (A : ℝ) ^ (3 / 8 : ℝ)

/-- The majorant in §9, keeping the factor two from the two linear terms. -/
def pairCost (K : ℝ) (A B : ℕ) :=
  2 * K * shortWeight K A * shortWeight K B +
    K ^ (3 / 2 : ℝ) * tailWeight A * tailWeight B

variable {K : ℝ} {A B : ℕ}

theorem shortWeight_nonneg (K : ℝ) (A : ℕ) : 0 ≤ shortWeight K A :=
  sum_nonneg fun _ _ ↦ by positivity

theorem divisorCount_nonneg (A : ℕ) : 0 ≤ divisorCount A := Nat.cast_nonneg _

theorem tailWeight_nonneg (A : ℕ) : 0 ≤ tailWeight A :=
  div_nonneg (divisorCount_nonneg _) (by positivity)

theorem pairCost_nonneg (hk : 0 ≤ K) (A B : ℕ) : 0 ≤ pairCost K A B := by
  unfold pairCost
  have ha := shortWeight_nonneg K A
  have hb := shortWeight_nonneg K B
  have hc := tailWeight_nonneg A
  have hd := tailWeight_nonneg B
  positivity

theorem factors_swap {p : ℕ × ℕ} (hp : p ∈ factors K A) : p.swap ∈ factors K A := by
  obtain ⟨⟨he,h0⟩,h1,h2⟩ := mem_factors.mp hp
  exact mem_factors.mpr ⟨⟨(mul_comm _ _).trans he, h0⟩,h2,h1⟩

theorem shortWeight_swap (K : ℝ) (A : ℕ) :
    ∑ p ∈ factors K A, (√(p.2 : ℝ))⁻¹ = shortWeight K A := by
  unfold shortWeight
  exact sum_bij' (fun p _ ↦ p.swap) (fun p _ ↦ p.swap)
    (fun _ hp ↦ factors_swap hp) (fun _ hp ↦ factors_swap hp)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem factors_fst_inj (K : ℝ) (A : ℕ) : Set.InjOn Prod.fst (factors K A : Set (ℕ × ℕ)) := by
  intro p hp q hq he
  have ha := (mem_factors.mp hp).1.1
  have hb := (mem_factors.mp hq).1.1
  refine Prod.ext he (mul_left_cancel₀ (factors_pos hp).1.ne' ?_)
  rw [ha, he, hb]

theorem factors_fst_mem {p : ℕ × ℕ} (hp : p ∈ factors K A) : p.1 ∈ A.divisors :=
  Nat.fst_mem_divisors_of_mem_antidiagonal (mem_filter.mp hp).1

theorem factors_count (K : ℝ) (A : ℕ) : ((factors K A).card : ℝ) ≤ divisorCount A := by
  apply Nat.cast_le.mpr
  exact card_le_card_of_injOn Prod.fst (fun _ hp ↦ factors_fst_mem hp) (factors_fst_inj K A)

theorem factors_cap {p : ℕ × ℕ} (hp : p ∈ factors K A) : (A : ℝ) ≤ K * p.1 := by
  have he := (mem_factors.mp hp).1.1
  have hs := (mem_factors.mp hp).2.2
  rw [← he, Nat.cast_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)

end
end
end ConductorCutoffs
