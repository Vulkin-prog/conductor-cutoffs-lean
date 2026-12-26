module

public import ConductorCutoffs.RatioEnergy

/-! # A criterion on either of the two Gram matrices -/

namespace ConductorCutoffs.Restricted
open Finset FreeNumerator FreeNumerator.Conduct Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {A B : Finset ℕ} {X K Z L : ℝ} {g W : ℕ → ℕ → ℝ}

def gram (B : Finset ℕ) (W : ℕ → ℕ → ℝ) (i j : ℕ) := ∑ b ∈ B, W i b * W j b

def action (A : Finset ℕ) (W : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (b : ℕ) :=
  ∑ i ∈ A, W i b * x i

theorem off_bound (p : Logs X Z) (h : bounded A K) (hs : A ⊆ upto (2*X))
    (hk : K ≤ Z) (hl : 0 ≤ L)
    (hg : ∀ i ∈ A, ∀ j ∈ A, g i j ^ 2 ≤ L^2 * rate i j) (x : ℕ → ℝ) :
    ∑ t ∈ off A, g t.1 t.2 * (x t.1 * x t.2) ≤ (L * Z^17) * ∑ i ∈ A, x i ^ 2 := by
  have hz := p.pos
  have he : ∑ t ∈ off A, g t.1 t.2 ^ 2 ≤ (L * Z^17)^2 := by
    refine le_trans (sum_le_sum
      (g := fun t ↦ L^2 * rate t.1 t.2) (fun t ht ↦ ?_)) ?_
    · obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp ht).1
      exact hg _ hi _ hj
    rw [← mul_sum,mul_pow]
    refine mul_le_mul_of_nonneg_left ((rate_sum p h hs).trans ?_) (sq_nonneg _)
    rw [pow_succ' Z 16,mul_pow]
    exact mul_le_mul_of_nonneg_right (hk.trans (le_self_pow₀ p.one (by decide))) (sq_nonneg _)
  have ht : ∑ t ∈ off A, (x t.1 * x t.2)^2 ≤ (∑ i ∈ A, x i^2)^2 := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)).trans_eq ?_
    rw [sum_product,sq (∑ i ∈ A, x i^2),sum_mul_sum]
    simp only [mul_pow]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (L*Z^17)]
  exact (sum_mul_sq_le_sq_mul_sq (off A) (fun t ↦ g t.1 t.2)
    (fun t ↦ x t.1 * x t.2)).trans (mul_le_mul he ht (sum_nonneg fun _ _ ↦ sq_nonneg _)
      (sq_nonneg _))

theorem diagonal_split (A : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ A, ∑ j ∈ A, f i j =
      (∑ t ∈ off A, f t.1 t.2) + ∑ i ∈ A, f i i := by
  have he := sum_filter_add_sum_filter_not (A ×ˢ A) (fun t ↦ t.1 ≠ t.2) (fun t ↦ f t.1 t.2)
  rw [sum_product] at he
  rw [← he]
  congr 1
  rw [sum_filter,sum_product]
  exact sum_congr rfl fun i hi ↦ by simp [hi]

theorem gram_estimate (p : Logs X Z) (h : bounded A K) (hs : A ⊆ upto (2*X))
    (hk : K ≤ Z) (hl : 0 ≤ L)
    (hg : ∀ i ∈ A, ∀ j ∈ A, gram B W i j ^ 2 ≤ L^2 * rate i j) (x : ℕ → ℝ) :
    ∑ b ∈ B, action A W x b ^ 2 ≤ (L * Z^18) * ∑ i ∈ A, x i ^ 2 := by
  have he : ∑ b ∈ B, action A W x b ^ 2 =
      ∑ i ∈ A, ∑ j ∈ A, gram B W i j * (x i * x j) := by
    simp only [action,gram,sq,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun b _ ↦ by ring
  have hd : ∑ i ∈ A, gram B W i i * (x i * x i) ≤ L * ∑ i ∈ A, x i^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    have ht := hg i hi i hi
    rw [rate_self (h.pos _ hi),mul_one] at ht
    rw [← sq]
    exact mul_le_mul_of_nonneg_right (le_of_sq_le_sq ht hl) (sq_nonneg _)
  rw [he,diagonal_split]
  refine (add_le_add (off_bound p h hs hk hl hg x) hd).trans ?_
  rw [← add_mul,← mul_add_one]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hl) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [pow_succ Z 17]
  nlinarith [one_le_pow₀ (n := 17) p.one,(by norm_num : (2:ℝ) ≤ 2^20).trans p.big]

theorem transpose {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x : ℕ → ℝ, ∑ b ∈ B, action A W x b ^ 2 ≤ C * ∑ i ∈ A, x i ^ 2)
    (y : ℕ → ℝ) :
    ∑ i ∈ A, action B (flip W) y i ^ 2 ≤ C * ∑ b ∈ B, y b ^ 2 := by
  let x := action B (flip W) y
  let T := ∑ i ∈ A, x i ^ 2
  have ht : 0 ≤ T := sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases ht.eq_or_lt with he|hp
  · exact he.ge.trans (mul_nonneg hc (sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hs : T = ∑ b ∈ B, action A W x b * y b := by
    calc
      _ = ∑ i ∈ A, x i * ∑ b ∈ B, W i b * y b :=
        sum_congr rfl fun i _ ↦ sq (x i)
      _ = _ := by
        simp only [action,mul_sum,sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  apply le_of_mul_le_mul_left _ hp
  change T * T ≤ _
  rw [← sq]
  calc
    _ ≤ _ := hs.symm ▸ sum_mul_sq_le_sq_mul_sq B (action A W x) y
    _ ≤ _ := mul_le_mul_of_nonneg_right (h x) (sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = _ := by unfold T; ring

end
end
end ConductorCutoffs.Restricted
