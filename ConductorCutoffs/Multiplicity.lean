module

public import ConductorCutoffs.Height
public import ConductorCutoffs.Incidence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Multiplicity of the nontrivial ratios in §9 -/

namespace ConductorCutoffs
open Finset Real

@[expose] public section
noncomputable section

/-- Ordered pairs, with the ratio in numerator-first order. -/
def ratioFiber (A : Finset ℚ) (z : ℚ) :=
  (A ×ˢ A).filter (fun p ↦ p.1 / p.2 = z)

/-- The hypothesis (multiplicity) in Theorem 9.1. -/
structure RatioBound (A : Finset ℚ) (D : ℝ) : Prop where
  one : 1 ≤ D
  pos : ∀ a ∈ A, 0 < a
  fiber : ∀ z : ℚ, 0 < z → z ≠ 1 → ((ratioFiber A z).card : ℝ) ≤ D

variable {A B : Finset ℚ} {D : ℝ}

theorem mem_ratioFiber {z : ℚ} {p : ℚ × ℚ} :
    p ∈ ratioFiber A z ↔ (p.1 ∈ A ∧ p.2 ∈ A) ∧ p.1 / p.2 = z := by
  simp only [ratioFiber, mem_filter, mem_product]

theorem RatioBound.mono (h : RatioBound A D) (hs : B ⊆ A) : RatioBound B D := by
  refine ⟨h.one, fun a ha ↦ h.pos a (hs ha), fun z hz hn ↦ ?_⟩
  apply le_trans _ (h.fiber z hz hn)
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (product_subset_product hs hs)))

theorem RatioBound.positive (h : RatioBound A D) : 0 < D := zero_lt_one.trans_le h.one

/-- Repeated representations are harmless if each of two columns
encodes distinct entries and their ratio is fixed. -/
theorem RatioBound.common_bound {ι κ : Type*} (h : RatioBound A D)
    (I : Finset ι) (P : ι → κ → Prop) [∀ i j, Decidable (P i j)]
    (j k : κ) (f : ι → ℚ) (g : ι → ℚ) (z : ℚ) (hz : 0 < z) (hn : z ≠ 1)
    (hf : ∀ i ∈ I, P i j → f i ∈ A) (hg : ∀ i ∈ I, P i k → g i ∈ A)
    (he : ∀ i ∈ I, f i / g i = z) (hi : Set.InjOn f ↑I) :
    common I P j k ≤ D := by
  refine le_trans ?_ (h.fiber z hz hn)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun i ↦ (f i,g i))
  · intro i hmem
    obtain ⟨hI,hj,hk⟩ := mem_filter.mp hmem
    exact mem_ratioFiber.mpr ⟨⟨hf i hI hj, hg i hI hk⟩, he i hI⟩
  · intro i hi' l hl e
    exact hi (mem_filter.mp hi').1 (mem_filter.mp hl).1 (congrArg Prod.fst e)

def gridPoint (t : ℚ) (m n : ℕ) := t * m / n

variable {H S : Finset ℕ} {t : ℚ}

theorem RatioBound.common_denominators (h : RatioBound A D)
    (ht : 0 < t) (hH : ∀ m ∈ H, 0 < m) {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hne : n ≠ k) :
    common H (fun m l ↦ gridPoint t m l ∈ A) n k ≤ D := by
  apply h.common_bound H _ n k (fun m ↦ gridPoint t m n) (fun m ↦ gridPoint t m k)
    (k/n) (by positivity) _ (fun _ _ h' ↦ h') (fun _ _ h' ↦ h')
  · intro m hm
    have hm' := hH _ hm
    unfold gridPoint
    field_simp
  · intro m _ l _ he
    dsimp only [gridPoint] at he
    have hj := (div_left_inj₀ (show (n : ℚ) ≠ 0 by positivity)).mp he
    exact_mod_cast mul_left_cancel₀ ht.ne' hj
  · exact (div_ne_one_of_ne (by exact_mod_cast hne.symm : (k : ℚ) ≠ n))

theorem RatioBound.common_numerators (h : RatioBound A D)
    (ht : 0 < t) (hS : ∀ n ∈ S, 0 < n) {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hne : m ≠ k) :
    common S (fun n l ↦ gridPoint t l n ∈ A) m k ≤ D := by
  apply h.common_bound S _ m k (fun n ↦ gridPoint t m n) (fun n ↦ gridPoint t k n)
    (m/k) (by positivity) _ (fun _ _ h' ↦ h') (fun _ _ h' ↦ h')
  · intro n hn
    have hn' := hS _ hn
    unfold gridPoint
    field_simp
  · intro n _ l _ he
    dsimp only [gridPoint] at he
    rw [div_eq_mul_inv, div_eq_mul_inv] at he
    exact_mod_cast inv_injective (mul_left_cancel₀ (show t * (m : ℚ) ≠ 0 by positivity) he)
  · exact div_ne_one_of_ne (by exact_mod_cast hne : (m : ℚ) ≠ k)

end
end
end ConductorCutoffs
