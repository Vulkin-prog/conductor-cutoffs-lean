module

public import ConductorCutoffs.OffDiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Small heights by direct summation over the two coordinates -/

namespace ConductorCutoffs
open Finset

@[expose] public section
noncomputable section

def triangular (m n : ℕ) : ℝ := if n ≤ m then (m : ℝ)⁻¹ else 0

theorem triangular_le (m n : ℕ) :
    (↑(max m n) : ℝ)⁻¹ ≤ triangular m n + triangular n m := by
  rcases le_total m n with he | he
  · rw [max_eq_right he, triangular, triangular, ite_eq_left he]
    exact le_add_of_nonneg_left (by split <;> positivity)
  · rw [max_eq_left he, triangular, triangular, ite_eq_left he]
    exact le_add_of_nonneg_right (by split <;> positivity)

theorem triangular_sum {T : ℝ} (ht : 0 ≤ T) :
    ∑ m ∈ positiveBox T, ∑ n ∈ positiveBox T, triangular m n ≤ T := by
  refine le_trans ?_ (positiveBox_card ht)
  suffices hh : ∀ m ∈ positiveBox T, ∑ n ∈ positiveBox T, triangular m n ≤ 1 by
    simpa only [nsmul_eq_mul, mul_one] using sum_le_card_nsmul _ _ _ hh
  intro m hm
  have hp := ((mem_positiveBox m ht).mp hm).1
  have hs : (positiveBox T).filter (fun n ↦ n ≤ m) ⊆ Icc 1 m := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨((mem_positiveBox n ht).mp h1).1,h2⟩
  have hc := card_le_card hs
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  unfold triangular
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one (by positivity)]
  exact Nat.cast_le.mpr hc

theorem box_reciprocals {T : ℝ} (ht : 0 ≤ T) :
    ∑ z ∈ positiveBox T ×ˢ positiveBox T, (↑(max z.1 z.2) : ℝ)⁻¹ ≤ 2*T := by
  rw [sum_product]
  refine le_trans (sum_le_sum fun m _ ↦ sum_le_sum fun n _ ↦ triangular_le m n) ?_
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun m n ↦ triangular n m), two_mul]
  exact add_le_add (triangular_sum ht) (triangular_sum ht)

variable {A I J : Finset ℚ} {D T : ℝ}

theorem RatioBound.small_height (h : RatioBound A D) (hi : I ⊆ A) (hj : J ⊆ A) (ht : 0 ≤ T) :
    ∑ p ∈ offDiagPairs I J with (height p.1 p.2 : ℝ) ≤ T, heightKernel p.1 p.2 ≤ 2*D*T := by
  let S := (offDiagPairs I J).filter fun p ↦ (height p.1 p.2 : ℝ) ≤ T
  have hs : S ⊆ offDiagPairs A A := (filter_subset _ _).trans (offDiag_subset hi hj)
  have he (p) (hp : p ∈ S) : code p ∈ positiveBox T ×ˢ positiveBox T := by
    obtain ⟨⟨h1,h2⟩,_⟩ := mem_offDiagPairs.mp (hs hp)
    have hu := h.pos _ h1
    have hv := h.pos _ h2
    have hh := (mem_filter.mp hp).2
    rw [height, Nat.cast_max, max_le_iff] at hh
    exact mem_product.mpr ⟨(mem_positiveBox _ ht).mpr ⟨top_pos hu hv,hh.1⟩,
      (mem_positiveBox _ ht).mpr ⟨top_pos hv hu,hh.2⟩⟩
  refine (h.weighted_codes hs _ he (fun z ↦ (↑(max z.1 z.2) : ℝ)⁻¹) (by intros; positivity)).trans ?_
  exact (mul_le_mul_of_nonneg_left (box_reciprocals ht) h.positive.le).trans_eq (by ring)

end
end
end ConductorCutoffs
