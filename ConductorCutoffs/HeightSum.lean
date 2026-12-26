module

public import ConductorCutoffs.Threshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Summing reciprocal heights on either side of a real cutoff -/

namespace ConductorCutoffs
open Real Finset

@[expose] public section
noncomputable section

variable {ι : Type*} {B T : ℝ}

/-- One shell of width ratio 16. -/
theorem reciprocal_shell (s : Finset ι) (f : ι → ℝ) (ht : 0 < T) {z : ℝ} (hz : 1 ≤ z)
    (hb : ∀ y : ℝ, 1 ≤ y → ((s.filter (fun i ↦ f i ≤ y^4*T)).card : ℝ) ≤ B*T*y^3) :
    ∑ i ∈ s.filter (fun i ↦ z^4*T < f i) with f i ≤ (2*z)^4*T, (f i)⁻¹ ≤ 8*B/z := by
  have hp := zero_lt_one.trans_le hz
  have hh : 0 < z^4*T := by positivity
  let U := (s.filter (fun i ↦ z^4*T < f i)).filter (fun i ↦ f i ≤ (2*z)^4*T)
  have hc : (U.card : ℝ) ≤ B*T*(2*z)^3 := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hb (2*z) (by linarith))
    exact filter_subset_filter _ (filter_subset _ _)
  have hl (i) (hi : i ∈ U) : (f i)⁻¹ ≤ (z^4*T)⁻¹ :=
    inv_anti₀ hh (mem_filter.mp (mem_filter.mp hi).1).2.le
  refine (sum_le_card_nsmul U _ _ hl).trans ?_
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (z^4*T)⁻¹)).trans_eq (by field_simp; ring)

/-- Induction on the number of remaining shells, uniformly in the initial scale. -/
theorem reciprocal_tail_bounded (s : Finset ι) (f : ι → ℝ) (ht : 0 < T) (hB : 0 ≤ B)
    (hb : ∀ y : ℝ, 1 ≤ y → ((s.filter (fun i ↦ f i ≤ y^4*T)).card : ℝ) ≤ B*T*y^3)
    (n : ℕ) {z : ℝ} (hz : 1 ≤ z) (hu : ∀ i ∈ s, f i ≤ (2^n*z)^4*T) :
    ∑ i ∈ s with z^4*T < f i, (f i)⁻¹ ≤ 16*B/z := by
  have hp := zero_lt_one.trans_le hz
  induction n generalizing z with
  | zero =>
    simp only [pow_zero, one_mul] at hu
    have he : s.filter (fun i ↦ z^4*T < f i) = ∅ :=
      filter_eq_empty_iff.mpr fun i hi ↦ not_lt.mpr (hu i hi)
    rw [he, sum_empty]
    positivity
  | succ n ih =>
    have hz' : 1 ≤ 2*z := by linarith
    have hu' (i) (hi : i ∈ s) : f i ≤ (2^n*(2*z))^4*T := by
      simpa only [pow_succ, mul_assoc] using hu i hi
    have hnext := ih hz' hu' (by positivity)
    rw [← sum_filter_add_sum_filter_not _ (fun i ↦ f i ≤ (2*z)^4*T)]
    refine (add_le_add (reciprocal_shell s f ht hz hb) ?_).trans_eq
      (show 8*B/z + 16*B/(2*z) = 16*B/z by field_simp; ring)
    have he : z^4*T ≤ (2*z)^4*T :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le (by linarith) 4) ht.le
    have hs : (s.filter (fun i ↦ z^4*T < f i)).filter (fun i ↦ ¬ f i ≤ (2*z)^4*T) =
        s.filter (fun i ↦ (2*z)^4*T < f i) := by
      ext i
      simp only [mem_filter, not_le]
      exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,he.trans_lt h.2⟩,h.2⟩⟩
    rw [hs]
    exact hnext

theorem reciprocal_tail (s : Finset ι) (f : ι → ℝ) (ht : 0 < T) (hB : 0 ≤ B)
    (hb : ∀ y : ℝ, 1 ≤ y → ((s.filter (fun i ↦ f i ≤ y^4*T)).card : ℝ) ≤ B*T*y^3) :
    ∑ i ∈ s with T < f i, (f i)⁻¹ ≤ 16*B := by
  obtain ⟨L,hL⟩ := (s.image f).exists_le
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (L/T) (by norm_num : (1:ℝ) < 2)
  have hu (i) (hi : i ∈ s) : f i ≤ ((2:ℝ)^n*1)^4*T := by
    rw [mul_one]
    exact (hL _ (mem_image_of_mem f hi)).trans (((div_lt_iff₀ ht).mp hn).le.trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)) ht.le))
  simpa only [one_pow, one_mul, div_one] using reciprocal_tail_bounded s f ht hB hb n le_rfl hu

end
end
end ConductorCutoffs
