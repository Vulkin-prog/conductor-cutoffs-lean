module

public import ConductorCutoffs.PrimitiveGrids

/-! # The common grid estimate and disjoint coefficient sets

All reduced fractions with denominator dividing l lie in one grid.
The common-grid large sieve also covers the grid of size one.
-/

namespace ConductorCutoffs.Grids
open Finset FreeNumerator PrimeVariance
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {M Y : ℝ} {l d : ℕ} {κ : Type*} {T : Finset κ}
    {J : κ → Finset ℕ} {α : ℕ → ℂ}

def transform (α : ℕ → ℂ) (J : Finset ℕ) (ξ : ℝ) :=
  ∑ m ∈ J, α m * PrimeVariance.phase (-(m*ξ))

def energy (α : ℕ → ℂ) (J : Finset ℕ) (d : ℕ) :=
  ∑ b ∈ units d, ‖transform α J (b/d)‖^2

theorem energy_nn (α : ℕ → ℂ) (J : Finset ℕ) (d : ℕ) : 0 ≤ energy α J d :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem grid_large (hm : 1 ≤ M) (hl : 0 < l) (z : ℕ → ℂ) :
    ∑ d ∈ l.divisors, Additive.energy z M d ≤
      (56*M+4*l) * l2 (box M) z ^ 2 := by
  let A := l.divisors
  let q (j : A) := j.val
  let : ∀ j, NeZero (q j) := fun j ↦ ⟨(Nat.pos_of_mem_divisors j.property).ne'⟩
  have hc : Farey.CommonBound q (l:ℝ) := fun i j ↦ ⟨l,hl,le_rfl,
    Nat.dvd_of_mem_divisors i.property,Nat.dvd_of_mem_divisors j.property⟩
  have ht (m : ℤ) (hh : m ∈ Additive.signed (box M)) : 0 ≤ m ∧ (m:ℝ) ≤ ((0:ℤ):ℝ)+2*M := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hh
    rw [Int.cast_zero,zero_add,Int.cast_natCast]
    exact ⟨by omega,le_box (by linarith) hn⟩
  have hall := Farey.sieve q Subtype.val_injective hc (by positivity) (by linarith)
    _ _ ht (fun m ↦ z m.toNat)
  rw [← sum_coe_sort A,← Additive.energy_sum q,l2_sq]
  simp only [Additive.sum_signed,Int.toNat_natCast,Int.cast_natCast] at hall
  rw [show 56*M+4*l = 28*(2*M)+4*l by ring]
  exact hall

theorem energy_mask {S : Finset ℕ} (h : S ⊆ box M) (α : ℕ → ℂ) (d : ℕ) :
    energy α S d = Additive.energy (Tree.masked (fun n ↦ conj (α n)) S) M d := by
  unfold energy Additive.energy
  refine sum_congr rfl fun b _ ↦ ?_
  rw [Additive.Z, Tree.mask_eq _ _ h, ← Complex.norm_conj (transform ..)]
  simp [transform,FreeNumerator.phase_agrees]

theorem grid_single {S : Finset ℕ} (hm : 1 ≤ M) (h : S ⊆ box M)
    (hl : 0 < l) (α : ℕ → ℂ) :
    ∑ d ∈ l.divisors, energy α S d ≤ (56*M+4*l) * ∑ m ∈ S, ‖α m‖^2 := by
  simp_rw [energy_mask h]
  simpa only [Tree.mask_l2 _ h,Complex.norm_conj] using
    grid_large hm hl (Tree.masked (fun n ↦ conj (α n)) S)

structure Chunks (M : ℝ) (α : ℕ → ℂ) (T : Finset κ) (J : κ → Finset ℕ) : Prop where
  size : 1 ≤ M
  sub : ∀ i ∈ T, J i ⊆ box M
  disjoint : Set.PairwiseDisjoint ↑T J
  coeff : ∑ m ∈ box M, ‖α m‖^2 ≤ M

def block (α : ℕ → ℂ) (T : Finset κ) (J : κ → Finset ℕ) (d : ℕ) :=
  ∑ b ∈ units d, ∑ i ∈ T, ‖transform α (J i) (b/d)‖^2

theorem block_nn (α : ℕ → ℂ) (T : Finset κ) (J : κ → Finset ℕ) (d : ℕ) :
    0 ≤ block α T J d := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

theorem block_eq (α : ℕ → ℂ) (T : Finset κ) (J : κ → Finset ℕ) (d : ℕ) :
    block α T J d = ∑ i ∈ T, energy α (J i) d := sum_comm

theorem grid (h : Chunks M α T J) (hl : 0 < l) :
    ∑ d ∈ l.divisors, block α T J d ≤ (56*M+4*l)*M := by
  have hm := h.size
  simp_rw [block_eq]
  rw [sum_comm]
  refine (sum_le_sum fun i hi ↦ grid_single hm (h.sub i hi) hl α).trans ?_
  rw [← mul_sum, ← sum_biUnion h.disjoint]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ h.coeff) (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr h.sub)
    (fun _ _ _ ↦ sq_nonneg _)

end
end
end ConductorCutoffs.Grids
