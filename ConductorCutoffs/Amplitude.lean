module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Int.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Grouping by coefficient magnitudes

Base 32 turns the imbalance of the two exponents 2/5 and 3/5 into
a geometric kernel of ratio 1/2 on the integer scale.
-/

namespace ConductorCutoffs
open Real Finset

@[expose] public section
noncomputable section

def decay (i j : ℤ) := (1/2 : ℝ) ^ (j-i).natAbs

theorem decay_nonneg (i j : ℤ) : 0 ≤ decay i j := by unfold decay; positivity

theorem decay_symm (i j : ℤ) : decay i j = decay j i := by
  rw [decay, decay, ← neg_sub, Int.natAbs_neg]

theorem decay_eq {i j : ℤ} (h : i ≤ j) : decay i j = (2:ℝ)^i / (2:ℝ)^j := by
  rw [decay, one_div, inv_pow, ← zpow_natCast, Int.natAbs_of_nonneg (sub_nonneg.mpr h),
    ← zpow_neg, neg_sub, zpow_sub₀ (by norm_num)]

private theorem decay_one_side (S : Finset ℤ) (i : ℤ)
    (hh : Set.InjOn (fun j ↦ (j-i).natAbs) ↑S) : ∑ j ∈ S, decay i j ≤ 2 := by
  have he := summable_geometric_two.sum_le_tsum (S.image (fun j ↦ (j-i).natAbs))
    (fun _ _ ↦ by positivity)
  rw [sum_image hh, tsum_geometric_two] at he
  exact he

theorem decay_sum (S : Finset ℤ) (i : ℤ) : ∑ j ∈ S, decay i j ≤ 4 := by
  rw [← sum_filter_add_sum_filter_not S (fun j ↦ i ≤ j)]
  refine (add_le_add (decay_one_side _ i ?_) (decay_one_side _ i ?_)).trans (by norm_num)
  all_goals
    intro x hx y hy he
    simp only [mem_coe, mem_filter] at hx hy
    dsimp only at he
    omega

/-- Left endpoint of the amplitude interval. -/
def base (i : ℤ) : ℝ := (32 : ℝ) ^ i

theorem base_pos (i : ℤ) : 0 < base i := by unfold base; positivity

theorem base_eq (i : ℤ) : base i = ((2:ℝ)^i)^5 := by
  rw [base, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  norm_num

variable {ι : Type*}

def positiveLevels (A : Finset ι) (x : ι → ℝ) :=
  (A.filter fun a ↦ 0 < x a).image (fun a ↦ Int.log 32 (x a))

def level (A : Finset ι) (x : ι → ℝ) (i : ℤ) :=
  (A.filter fun a ↦ 0 < x a).filter (fun a ↦ Int.log 32 (x a) = i)

def levelEnergy (A : Finset ι) (x : ι → ℝ) (i : ℤ) :=
  ∑ a ∈ level A x i, x a ^ 2

theorem level_nonneg (A : Finset ι) (x : ι → ℝ) (i : ℤ) : 0 ≤ levelEnergy A x i :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem level_subset (A : Finset ι) (x : ι → ℝ) (i : ℤ) : level A x i ⊆ A :=
  (filter_subset _ _).trans (filter_subset _ _)

theorem level_size {A : Finset ι} {x : ι → ℝ} {a : ι} {i : ℤ} (ha : a ∈ level A x i) :
    base i ≤ x a ∧ x a < 32 * base i := by
  obtain ⟨hp, rfl⟩ := mem_filter.mp ha
  have h := (mem_filter.mp hp).2
  have h1 := Int.zpow_log_le_self (by decide : 1 < 32) h
  have h2 := Int.lt_zpow_succ_log_self (by decide : 1 < 32) (x a)
  norm_num only [Nat.cast_ofNat] at h1 h2
  rw [zpow_add₀ (by norm_num), zpow_one, mul_comm] at h2
  exact ⟨h1,h2⟩

theorem level_lower (A : Finset ι) (x : ι → ℝ) (i : ℤ) :
    base i ^ 2 * (level A x i).card ≤ levelEnergy A x i := by
  have hh := sum_le_sum (s := level A x i) fun a ha ↦
    pow_le_pow_left₀ (base_pos i).le (level_size ha).1 2
  rw [sum_const, nsmul_eq_mul, mul_comm] at hh
  exact hh

theorem level_sum (A : Finset ι) (x : ι → ℝ) (f : ι → ℝ)
    (he : ∀ a ∈ A, f a ≠ 0 → 0 < x a) :
    ∑ i ∈ positiveLevels A x, ∑ a ∈ level A x i, f a = ∑ a ∈ A, f a := by
  refine (sum_fiberwise_of_maps_to (s := A.filter (fun a ↦ 0 < x a))
    (g := fun a ↦ Int.log 32 (x a)) (t := positiveLevels A x)
    (fun _ ha ↦ mem_image_of_mem _ ha) f).trans (sum_filter_of_ne he)

theorem level_energy_total (A : Finset ι) (x : ι → ℝ) :
    ∑ i ∈ positiveLevels A x, levelEnergy A x i ≤ ∑ a ∈ A, x a ^ 2 := by
  unfold levelEnergy level positiveLevels
  rw [sum_fiberwise_of_maps_to (fun _ ha ↦ mem_image_of_mem _ ha)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _

end
end
end ConductorCutoffs
