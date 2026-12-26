module

public import ConductorCutoffs.ResonatorSelect

/-! # Power savings for the directed quotient and the count of new primes -/

namespace ConductorCutoffs.Resonator
open Real Finset Filter Primes
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {s a b : Finset ℕ} {m n p : ℕ} {R : ℕ → ℝ} {y z : ℝ}
variable {η B C σ θ t A D ε : ℝ}

def far (y σ : ℝ) (m n : ℕ) := exp (σ*y) < gap m n

def near (y σ η : ℝ) (m n : ℕ) := (gap m n:ℝ) ≤ exp (σ*y) ∧ omega (gap m n) ≤ η * S y^2

def remote (a : Finset ℕ) (x : ℕ → ℝ) (y σ : ℝ) :=
  ∑ m ∈ a, ∑ n ∈ a with far y σ m n, pair x 2 m n

def close (a : Finset ℕ) (x : ℕ → ℝ) (y σ η : ℝ) :=
  ∑ m ∈ a, ∑ n ∈ a with near y σ η m n, pair x 1 m n

theorem gap_penalty (_hm : Squarefree m) (hn : Squarefree n) (t : ℝ) :
    ∏ p ∈ (gap m n).primeFactors, (p:ℝ)^t = (gap m n:ℝ)^t := by
  rw [Real.finsetProd_rpow _ _ (fun _ _ ↦ Nat.cast_nonneg _) t,← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree (hn.squarefree_of_dvd (gap_dvd ..))]

theorem Weights.remote_main (h : Weights s R) (ha : a ⊆ support s)
    (hy : 1 < y) (hb : 0 < B) (hp : ∀ p ∈ s, (p:ℝ) ≤ y^B) (σ : ℝ) :
    remote a (coeff s R) y σ ≤ exp (2*y^(1/4:ℝ)*total s R - σ*y*(1/(4*B))) := by
  let t := 1/(4*B)
  have ht : 0 < t := by unfold t; positivity
  have hh : ∀ p ∈ s, 0 ≤ (p:ℝ)^t ∧ (p:ℝ)^t ≤ y^(1/4:ℝ) := by
    intro p h₀
    refine ⟨by positivity,(Real.rpow_le_rpow (by positivity) (hp p h₀) ht.le).trans_eq ?_⟩
    rw [← rpow_mul (zero_le_one.trans hy.le),show B*t = 1/4 by unfold t; field_simp]
  have hu := h.tilt_gap (one_le_rpow hy.le (by norm_num : (0:ℝ) ≤ 1/4)) hh
  rw [exp_sub,le_div_iff₀ (exp_pos _),remote,sum_mul]
  refine le_trans ?_ hu
  let f (m n) := pair (coeff s R) 2 m n * (∏ p ∈ (gap m n).primeFactors, (p:ℝ)^t)
  have hf (m) (hm : m ∈ support s) (n) (hn : n ∈ support s) : 0 ≤ f m n :=
    mul_nonneg (h.pairs hm hn (by norm_num)) (prod_nonneg fun _ _ ↦ by positivity)
  refine le_trans (sum_le_sum (g := fun m ↦ ∑ n ∈ support s, f m n) ?_)
    (sum_le_sum_of_subset_of_nonneg ha fun m hm _ ↦ sum_nonneg (hf m hm))
  intro m hm
  rw [sum_mul]
  refine le_trans (sum_le_sum (g := f m) ?_) (sum_le_sum_of_subset_of_nonneg
    ((filter_subset _ _).trans ha) (fun n hn _ ↦ hf _ (ha hm) n hn))
  intro n hn
  obtain ⟨hn',hn''⟩ := mem_filter.mp hn
  unfold f
  rw [gap_penalty (h.primes.mem.mp (ha hm)).1 (h.primes.mem.mp (ha hn')).1,exp_mul]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (exp_pos _).le
    (show exp (σ*y) < (gap m n:ℝ) from hn'').le ht.le)
    (h.pairs (ha hm) (ha hn') (by norm_num))

theorem saved (a : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ m ∈ a, 0 ≤ x m) (y σ η : ℝ) :
    Gram.form a x ≤ close a x y σ η + remote a x y σ +
      exp (-(log 2)*η*S y^2) * pairSum a x 2 := by
  rw [← pairSum_one,pairSum,close,remote,pairSum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun m hm ↦ ?_
  rw [sum_filter,sum_filter,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun n hn ↦ ?_
  have h₁ := pair_nn (hx m hm) (hx n hn) (by norm_num : (0:ℝ) ≤ 1)
  have h₂ := pair_nn (hx m hm) (hx n hn) (by norm_num : (0:ℝ) ≤ 2)
  have ht := mul_nonneg (exp_pos (-(log 2)*η*S y^2)).le h₂
  unfold near far
  rcases le_or_gt (gap m n:ℝ) (exp (σ*y)) with h|h
  · rw [ite_eq_right (not_lt.mpr h),add_zero]
    split
    · exact le_add_of_nonneg_right ht
    next hc =>
      rw [zero_add,pair,pair,one_pow,mul_one,mul_left_comm]
      have hδ : η*S y^2 ≤ (delta m n:ℝ) :=
        le_trans (le_of_not_ge (fun hu ↦ hc ⟨h,hu⟩))
          (Nat.cast_le.mpr (Nat.le_add_right ..))
      refine le_mul_of_one_le_right (by simpa [pair] using h₁) ?_
      have he : (2:ℝ)^delta m n = exp (↑(delta m n)*log 2) := by
        rw [exp_natCast_mul,exp_log (by norm_num : (0:ℝ) < 2)]
      rw [he,← exp_add,one_le_exp_iff]
      linarith [mul_le_mul_of_nonneg_left hδ (log_pos (by norm_num : (1:ℝ)<2)).le]
  · rw [ite_eq_right (fun hu ↦ h.not_ge hu.1),ite_eq_left h,zero_add]
    refine le_trans ?_ (le_add_of_nonneg_right ht)
    rw [pair,pair,one_pow,mul_one]
    exact le_mul_of_one_le_right (by simpa [pair] using h₁) (one_le_pow₀ (by norm_num))

end
end
end ConductorCutoffs.Resonator
