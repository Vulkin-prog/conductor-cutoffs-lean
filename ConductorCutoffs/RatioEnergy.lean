module

public import ConductorCutoffs.OffDiagonal
public import ConductorCutoffs.TauWeights

/-! # Off-diagonal energy of a finite restricted family -/

namespace ConductorCutoffs.Restricted
open Finset FreeNumerator FreeNumerator.Conduct Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

def bounded (A : Finset ℕ) (K : ℝ) :=
  RatioBound (A.image (fun i : ℕ ↦ (i:ℚ))) K

def off (A : Finset ℕ) := (A ×ˢ A).filter (fun ij ↦ ij.1 ≠ ij.2)

variable {A B : Finset ℕ} {X K Z : ℝ}

theorem bounded.mono (h : bounded A K) (hs : B ⊆ A) : bounded B K :=
  RatioBound.mono h (image_mono _ hs)

theorem bounded.one (h : bounded A K) : 1 ≤ K := RatioBound.one h

theorem bounded.pos (h : bounded A K) (i : ℕ) (hi : i ∈ A) : 0 < i := by
  have he : (0:ℚ) < i := RatioBound.pos h _ (mem_image_of_mem _ hi)
  exact_mod_cast he

def rate (i j : ℕ) := harmonicTerm 4 (topPart i j) * harmonicTerm 4 (topPart j i)

theorem rate_self {i : ℕ} (hi : 0 < i) : rate i i = 1 := by
  simp [rate,harmonicTerm,topPart,div_self (by positivity : (i:ℚ) ≠ 0),divisorCount]

theorem rate_sum (p : Logs X Z) (h : bounded A K) (hs : A ⊆ upto (2*X)) :
    ∑ ij ∈ off A, rate ij.1 ij.2 ≤ K * (Z^16)^2 := by
  let f (ij : ℕ × ℕ) := ((ij.1:ℚ),(ij.2:ℚ))
  let D := A.image (fun i : ℕ ↦ (i:ℚ))
  let T := upto (2*X)
  have he : (off A).image f ⊆ offDiagPairs D D := by
    intro x hx
    obtain ⟨⟨i,j⟩,hh,rfl⟩ := mem_image.mp hx
    obtain ⟨hh,hne⟩ := mem_filter.mp hh
    obtain ⟨hi,hj⟩ := mem_product.mp hh
    exact mem_offDiagPairs.mpr ⟨⟨mem_image_of_mem _ hi,mem_image_of_mem _ hj⟩,
      fun e ↦ hne (Nat.cast_injective e)⟩
  have htop (i j : ℕ) (hi : i ∈ A) (hj : j ∈ A) : topPart i j ∈ T := by
    have hu := top_pos (Nat.cast_pos.mpr (h.pos _ hi)) (Nat.cast_pos.mpr (h.pos _ hj))
    refine mem_Ioc.mpr ⟨hu,?_⟩
    rw [top_nat (h.pos _ hi) (h.pos _ hj)]
    exact (Nat.div_le_self _ _).trans (mem_Ioc.mp (hs hi)).2
  have hc : ∀ ij ∈ (off A).image f, code ij ∈ T ×ˢ T := by
    intro x hx
    obtain ⟨⟨i,j⟩,hh,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hh).1
    exact mem_product.mpr ⟨htop _ _ hi hj,htop _ _ hj hi⟩
  have hi : Function.Injective f := fun _ _ e ↦ Prod.ext
    (Nat.cast_injective (congrArg Prod.fst e)) (Nat.cast_injective (congrArg Prod.snd e))
  have hu := RatioBound.weighted_codes h he _ hc
    (fun ij ↦ harmonicTerm 4 ij.1 * harmonicTerm 4 ij.2)
    (fun _ _ ↦ mul_nonneg (harmonicTerm_nn ..) (harmonicTerm_nn ..))
  rw [sum_image hi.injOn,sum_product] at hu
  simp only [← mul_sum,← sum_mul] at hu
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans h.one))
  rw [← sq]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ harmonicTerm_nn ..)
    (harm_upto p Subset.rfl 4) 2

end
end
end ConductorCutoffs.Restricted
