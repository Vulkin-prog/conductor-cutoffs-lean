module

public import ConductorCutoffs.ResonatorFactors

/-! # Four local alternatives for a pair of squarefree subproducts -/

namespace ConductorCutoffs.Resonator
open Real Finset Filter Primes
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {s a b : Finset ℕ} {m n p : ℕ} {R : ℕ → ℝ} {y z : ℝ}

def binary (s a : Finset ℕ) (f g : ℕ → ℝ) :=
  ∏ p ∈ s, if p ∈ a then f p else g p

theorem binary_eq (s a : Finset ℕ) (f g : ℕ → ℝ) :
    binary s a f g = (∏ p ∈ s ∩ a, f p) * ∏ p ∈ s \ a, g p := by
  rw [binary,prod_ite,filter_mem_eq_inter,filter_notMem_eq_sdiff]

theorem binary_sum (s : Finset ℕ) (f g : ℕ → ℝ) :
    ∑ a ∈ s.powerset, binary s a f g = ∏ p ∈ s, (f p+g p) := by
  rw [prod_add]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [binary_eq,inter_eq_right.mpr (mem_powerset.mp ha)]

def four (s a b : Finset ℕ) (l r c : ℕ → ℝ) :=
  binary s b (fun p ↦ if p ∈ a then c p else r p)
    (fun p ↦ if p ∈ a then l p else 1)

theorem four_eq (ha : a ⊆ s) (hb : b ⊆ s) (l r c : ℕ → ℝ) :
    four s a b l r c =
      (∏ p ∈ a ∩ b, c p) * (∏ p ∈ a \ b, l p) * ∏ p ∈ b \ a, r p := by
  have he : (s \ b) ∩ a = a \ b := by
    ext p
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨ha h.1,h.2⟩,h.1⟩⟩
  rw [four,binary_eq,inter_eq_right.mpr hb,prod_ite,prod_ite,filter_mem_eq_inter,
    filter_notMem_eq_sdiff,filter_mem_eq_inter,he,prod_const_one,mul_one,inter_comm b]
  ring

theorem four_sum (s : Finset ℕ) (l r c : ℕ → ℝ) :
    (∑ a ∈ s.powerset, ∑ b ∈ s.powerset, four s a b l r c) =
      ∏ p ∈ s, (1+c p+l p+r p) := by
  have h (a : Finset ℕ) : (∑ b ∈ s.powerset, four s a b l r c) =
      binary s a (fun p ↦ c p+l p) (fun p ↦ r p+1) := by
    unfold four
    rw [binary_sum,binary]
    refine prod_congr rfl fun p _ ↦ ?_
    split <;> simp_all
  simp_rw [h]
  rw [binary_sum]
  exact prod_congr rfl fun _ _ ↦ by ring

theorem split_product (a b : Finset ℕ) (R L H : ℕ → ℝ) (z : ℝ) :
    (∏ p ∈ a ∩ b, R p ^ 2 * L p) *
      (∏ p ∈ a \ b, z * R p / √(p:ℝ) * L p) *
      (∏ p ∈ b \ a, z * R p / √(p:ℝ) * H p) =
      (∏ p ∈ a, R p) * (∏ p ∈ b, R p) *
      (1/√(value (a \ b):ℝ) * (1/√(value (b \ a):ℝ))) *
      z^((b \ a).card + (a \ b).card) *
      (∏ p ∈ a, L p) * ∏ p ∈ b \ a, H p := by
  rw [← prod_inter_mul_prod_sdiff a b R,← prod_inter_mul_prod_sdiff b a R,
    ← prod_inter_mul_prod_sdiff a b L,inter_comm b a,pow_add]
  simp only [prod_mul_distrib,prod_div_distrib,prod_const,prod_pow,value,Nat.cast_prod,
    Real.sqrt_prod _ (fun _ _ ↦ Nat.cast_nonneg _)]
  ring

end
end
end ConductorCutoffs.Resonator
