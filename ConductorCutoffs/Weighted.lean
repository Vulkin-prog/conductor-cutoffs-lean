module

public import ConductorCutoffs.LevelPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Weighted bilinear estimate from mixed rectangle estimates -/

namespace ConductorCutoffs
open Real Finset

@[expose] public section
noncomputable section

theorem decay_energy (S T : Finset ℤ) (e : ℤ → ℝ) (he : ∀ i, 0 ≤ e i) :
    ∑ i ∈ S, ∑ j ∈ T, decay i j * e i ≤ 4 * ∑ i ∈ S, e i := by
  rw [mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (decay_sum T i) (he i)

theorem decay_energy_pair (S T : Finset ℤ) (e f : ℤ → ℝ)
    (he : ∀ i, 0 ≤ e i) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ S, ∑ j ∈ T, decay i j * (e i + f j) ≤ 4 * ((∑ i ∈ S, e i) + ∑ j ∈ T, f j) := by
  simp only [mul_add, sum_add_distrib]
  refine add_le_add (decay_energy _ _ _ he) ?_
  rw [sum_comm]
  refine le_trans (le_of_eq ?_) (decay_energy T S f hf)
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by rw [decay_symm]

variable {ι κ : Type*} {A : Finset ι} {W : ι → ι → ℝ} {C : ℝ}

theorem levels_expand (A : Finset ι) (W : ι → ι → ℝ) (x y : ι → ℝ)
    (hx : ∀ a ∈ A, 0 ≤ x a) (hy : ∀ a ∈ A, 0 ≤ y a) :
    ∑ i ∈ positiveLevels A x, ∑ j ∈ positiveLevels A y,
      ∑ a ∈ level A x i, ∑ b ∈ level A y j, x a * y b * W a b =
    ∑ a ∈ A, ∑ b ∈ A, x a * y b * W a b := by
  have he (a) : ∑ j ∈ positiveLevels A y, ∑ b ∈ level A y j, x a * y b * W a b =
      ∑ b ∈ A, x a * y b * W a b := by
    refine level_sum A y _ fun b hb hn ↦ (hy b hb).lt_of_ne ?_
    intro h
    simp [← h] at hn
  have hu (a) (ha : a ∈ A) (hn : ∑ b ∈ A, x a * y b * W a b ≠ 0) : 0 < x a := by
    refine (hx a ha).lt_of_ne fun h ↦ ?_
    simp [← h] at hn
  rw [← level_sum A x _ hu]
  exact sum_congr rfl fun _ _ ↦ by rw [sum_comm]; exact sum_congr rfl fun a _ ↦ he a

namespace RectangleBound

theorem weighted (h : RectangleBound A W C) (x y : ι → ℝ)
    (hx : ∀ a ∈ A, 0 ≤ x a) (hy : ∀ a ∈ A, 0 ≤ y a) :
    ∑ a ∈ A, ∑ b ∈ A, x a * y b * W a b ≤
      (4096*C) * ((∑ a ∈ A, x a ^ 2) + ∑ b ∈ A, y b ^ 2) := by
  rw [← levels_expand A W x y hx hy]
  refine le_trans (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ h.levels x y i j) ?_
  simp only [← mul_sum]
  have hc := h.constant
  have h1 := decay_energy_pair (positiveLevels A x) (positiveLevels A y)
    (levelEnergy A x) (levelEnergy A y) (level_nonneg _ _) (level_nonneg _ _)
  have h2 := h1.trans (mul_le_mul_of_nonneg_left
    (add_le_add (level_energy_total A x) (level_energy_total A y)) (by norm_num))
  exact (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1024*C)).trans_eq (by ring)

/-- Pull back a rectangle bound along any injective indexing of a subset. -/
theorem reindex (h : RectangleBound A W C) (S : Finset κ) (f : κ → ι)
    (hi : Set.InjOn f ↑S) (hs : ∀ a ∈ S, f a ∈ A) :
    RectangleBound S (fun a b ↦ W (f a) (f b)) C := by
  classical
  refine ⟨h.constant, (fun a ha b hb ↦ h.nonneg _ (hs _ ha) _ (hs _ hb)),
    (fun a ha b hb ↦ h.symm _ (hs _ ha) _ (hs _ hb)), ?_⟩
  intro I hI J hJ
  have hh (T : Finset κ) (ht : T ⊆ S) : T.image f ⊆ A := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact hs a (ht ha)
  have hb := h.cross _ (hh I hI) _ (hh J hJ)
  have h1 := hi.mono (show (I : Set κ) ⊆ S from hI)
  have h2 := hi.mono (show (J : Set κ) ⊆ S from hJ)
  rw [sum_image h1, card_image_of_injOn h1, card_image_of_injOn h2] at hb
  simp_rw [sum_image h2] at hb
  exact hb

theorem scale (h : RectangleBound A W C) {d : ℝ} (hd : 0 ≤ d) :
    RectangleBound A (fun a b ↦ d * W a b) (d*C) := by
  refine ⟨mul_nonneg hd h.constant, fun a ha b hb ↦ mul_nonneg hd (h.nonneg a ha b hb),
    fun a ha b hb ↦ congrArg _ (h.symm a ha b hb), ?_⟩
  intro I hI J hJ
  simp only [← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.cross I hI J hJ) hd

end RectangleBound
end
end
end ConductorCutoffs
