module

public import ConductorCutoffs.Amplitude
public import ConductorCutoffs.CrossRatios
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From rectangle bounds to weighted pairs of levels -/

namespace ConductorCutoffs
open Real Finset

@[expose] public section
noncomputable section

/-- Abstract hypothesis on a nonnegative symmetric kernel. -/
structure RectangleBound {ι : Type*} (A : Finset ι) (W : ι → ι → ℝ) (C : ℝ) : Prop where
  constant : 0 ≤ C
  nonneg : ∀ a ∈ A, ∀ b ∈ A, 0 ≤ W a b
  symm : ∀ a ∈ A, ∀ b ∈ A, W a b = W b a
  cross : ∀ I ⊆ A, ∀ J ⊆ A, ∑ a ∈ I, ∑ b ∈ J, W a b ≤ C * mixedSize I.card J.card

theorem scaled_mixed {a b I J X Y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hi : 0 ≤ I) (hj : 0 ≤ J)
    (hx : (a^5)^2 * I ≤ X) (hy : (b^5)^2 * J ≤ Y) :
    (a^5 * b^5) * mixedSize I J ≤ (a/b) * (X+Y) := by
  have hp := (show 0 ≤ (a^5)^2*I by positivity).trans hx
  have hq := (show 0 ≤ (b^5)^2*J by positivity).trans hy
  have h1 := pow_le_pow_left₀ (by positivity) (hx.trans (le_add_of_nonneg_right hq)) 4
  have h2 := pow_le_pow_left₀ (by positivity) (hy.trans (le_add_of_nonneg_left hp)) 6
  rw [div_mul_eq_mul_div, le_div_iff₀ hb]
  apply (pow_le_pow_iff_left₀ (by unfold mixedSize; positivity) (by positivity)
    (by decide : 10 ≠ 0)).mp
  rw [mul_pow, mul_pow, mixedSize_pow hi hj]
  calc
    _ = a^10 * (((a^5)^2*I)^4 * ((b^5)^2*J)^6) := by ring
    _ ≤ a^10 * ((X+Y)^4 * (X+Y)^6) := mul_le_mul_of_nonneg_left
      (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring

variable {ι : Type*} {A : Finset ι} {W : ι → ι → ℝ} {C : ℝ}

theorem mixed_levels (A : Finset ι) (x y : ι → ℝ) {i j : ℤ} (h : i ≤ j) :
    base i * base j * mixedSize (level A x i).card (level A y j).card ≤
    decay i j * (levelEnergy A x i + levelEnergy A y j) := by
  rw [decay_eq h, base_eq, base_eq]
  exact scaled_mixed (by positivity) (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by rw [← base_eq]; exact level_lower _ _ _) (by rw [← base_eq]; exact level_lower _ _ _)

namespace RectangleBound

theorem ordered (h : RectangleBound A W C) (x y : ι → ℝ) {i j : ℤ} (hij : i ≤ j) :
    ∑ a ∈ level A x i, ∑ b ∈ level A y j, x a * y b * W a b ≤
      (1024*C) * (decay i j * (levelEnergy A x i + levelEnergy A y j)) := by
  have hp := base_pos i
  have hq := base_pos j
  have hl := level_subset A x i
  have hr := level_subset A y j
  have hb := h.cross _ hl _ hr
  calc
    _ ≤ ∑ a ∈ level A x i, ∑ b ∈ level A y j, (32 * base i) * (32 * base j) * W a b := by
      refine sum_le_sum fun a ha ↦ sum_le_sum fun b hb' ↦ ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul (level_size ha).2.le (level_size hb').2.le
        (hq.le.trans (level_size hb').1) (by positivity)) (h.nonneg _ (hl ha) _ (hr hb'))
    _ = (32 * base i) * (32 * base j) * ∑ a ∈ level A x i, ∑ b ∈ level A y j, W a b := by
      simp only [← mul_sum]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (32 * base i) * (32 * base j))).trans ?_
      have hc := h.constant
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
        (mixed_levels A x y hij) (show 0 ≤ 1024*C by positivity))
      ring

theorem levels (h : RectangleBound A W C) (x y : ι → ℝ) (i j : ℤ) :
    ∑ a ∈ level A x i, ∑ b ∈ level A y j, x a * y b * W a b ≤
      (1024*C) * (decay i j * (levelEnergy A x i + levelEnergy A y j)) := by
  rcases le_total i j with he | he
  · exact h.ordered x y he
  rw [sum_comm, decay_symm, add_comm (levelEnergy A x i)]
  refine le_trans (le_of_eq ?_) (h.ordered y x he)
  refine sum_congr rfl fun b hb ↦ sum_congr rfl fun a ha ↦ ?_
  rw [mul_comm (x a), h.symm a (level_subset _ _ _ ha) b (level_subset _ _ _ hb)]

end RectangleBound
end
end
end ConductorCutoffs
