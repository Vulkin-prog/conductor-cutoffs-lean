module

public import ConductorCutoffs.DivisorWeights
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Positivity

/-! # Harmonic moments of the number of divisors

Submultiplicativity of the divisor count gives an elementary induction.
This supplies an explicit exponent without appealing to a mean value estimate.
-/

namespace ConductorCutoffs
open Finset Real

@[expose] public section
noncomputable section

theorem divisorCount_nn (n : ℕ) : 0 ≤ divisorCount n := Nat.cast_nonneg _

theorem divisorCount_one_le {n : ℕ} (hn : 0 < n) : 1 ≤ divisorCount n :=
  Nat.one_le_cast.mpr (card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩)

theorem divisorCount_submul (a b : ℕ) :
    divisorCount (a*b) ≤ divisorCount a * divisorCount b := by
  unfold divisorCount
  rw [← Nat.cast_mul, ← card_product]
  apply Nat.cast_le.mpr
  apply card_le_card_of_surjOn (fun p ↦ p.1 * p.2)
  intro n hn
  obtain ⟨h,h0⟩ := Nat.mem_divisors.mp hn
  obtain ⟨d,e,hd,he,hde⟩ := Nat.dvd_mul.mp h
  exact ⟨(d,e), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd,left_ne_zero_of_mul h0⟩,
    Nat.mem_divisors.mpr ⟨he,right_ne_zero_of_mul h0⟩⟩, hde⟩

theorem sum_antidiagonal_le_square (N : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal, f p.1 * f p.2 ≤
      (∑ i ∈ Icc 1 N, f i)^2 := by
  have hd : Set.PairwiseDisjoint ↑(Icc 1 N) Nat.divisorsAntidiagonal := by
    intro m _ n _ hmn
    apply disjoint_left.mpr
    intro p hp hq
    exact hmn ((Nat.mem_divisorsAntidiagonal.mp hp).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hq).1)
  have hs : (Icc 1 N).biUnion Nat.divisorsAntidiagonal ⊆ Icc 1 N ×ˢ Icc 1 N := by
    intro p hp
    obtain ⟨n,hn,he⟩ := mem_biUnion.mp hp
    have hu {a : ℕ} (ha : a ∈ n.divisors) : a ∈ Icc 1 N :=
      mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha,(Nat.divisor_le ha).trans (mem_Icc.mp hn).2⟩
    exact mem_product.mpr ⟨hu (Nat.fst_mem_divisors_of_mem_antidiagonal he),
      hu (Nat.snd_mem_divisors_of_mem_antidiagonal he)⟩
  rw [← sum_biUnion hd, sq, sum_mul_sum, ← sum_product']
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ mul_nonneg (hf _) (hf _))

def harmonicTerm (k n : ℕ) := divisorCount n ^ k / n

theorem harmonicTerm_nn (k n : ℕ) : 0 ≤ harmonicTerm k n :=
  div_nonneg (pow_nonneg (divisorCount_nn _) _) (Nat.cast_nonneg _)

theorem harmonicTerm_step (k n : ℕ) :
    harmonicTerm (k+1) n ≤ ∑ p ∈ n.divisorsAntidiagonal, harmonicTerm k p.1 * harmonicTerm k p.2 := by
  have he : ∑ _ ∈ n.divisorsAntidiagonal, harmonicTerm k n = harmonicTerm (k+1) n := by
    rw [Nat.sum_divisorsAntidiagonal (fun _ _ ↦ harmonicTerm k n), sum_const,
      nsmul_eq_mul, harmonicTerm, harmonicTerm, pow_succ', ← mul_div_assoc]
    rfl
  rw [← he]
  refine sum_le_sum fun p hp ↦ ?_
  have h := (Nat.mem_divisorsAntidiagonal.mp hp).1
  unfold harmonicTerm
  rw [div_mul_div_comm, ← mul_pow, ← Nat.cast_mul, h]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (divisorCount_nn n)
    (h ▸ divisorCount_submul p.1 p.2) _) (Nat.cast_nonneg _)

theorem harmonic_moment (k N : ℕ) :
    ∑ i ∈ Icc 1 N, harmonicTerm k i ≤ (1 + log N)^(2^k : ℕ) := by
  induction k with
  | zero =>
    simpa [harmonicTerm, harmonic_eq_sum_Icc] using harmonic_le_one_add_log N
  | succ k ih =>
    refine (sum_le_sum (fun n _ ↦ harmonicTerm_step k n)).trans ?_
    rw [pow_succ 2, pow_mul]
    exact (sum_antidiagonal_le_square N _ (harmonicTerm_nn k)).trans
      (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ harmonicTerm_nn _ _) ih _)

/-- Uniform real-exponent form, including zero. -/
theorem divisor_harmonic_moment (α : ℝ) (N : ℕ) :
    ∑ i ∈ Icc 1 N, divisorCount i ^ α / i ≤ (1 + log N)^(2^⌈α⌉₊ : ℕ) := by
  refine le_trans (sum_le_sum fun i hi ↦ ?_) (harmonic_moment _ _)
  rw [harmonicTerm, ← rpow_natCast]
  exact div_le_div_of_nonneg_right
    (rpow_le_rpow_of_exponent_le (divisorCount_one_le (mem_Icc.mp hi).1)
      (Nat.le_ceil _)) (Nat.cast_nonneg _)

end
end
end ConductorCutoffs
