module

public import ConductorCutoffs.PrimitiveWindow

/-! # Deterministic dissipation estimate for the exceptional indices -/

namespace ConductorCutoffs.Signs
open Real Finset Filter ArithmeticFunction PrimeVariance
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {d e f g h j k l m n p q r x z : ℕ} {a : ℤ} {X Y M N V Q D : ℝ}
open FreeNumerator Resonator Primes
variable {F G : ℕ → ℝ} {y B θ σ η K c A r' : ℝ} {s : Finset ℕ} {γ : ℕ → ℝ}
variable {ι : Type*} {P : Classes ι}

theorem combined (hd : Good a d) (he : Good a e)
    (hu : (d:ℝ) ≤ exp (θ*y)) (hM : 0 < M) (h₁ : 0 ≤ γ d) (h₂ : 0 ≤ γ e)
    (n : ℕ) (σ : ℝ) :
    γ d * γ e * av M (pairAt a d e n) ≤
      (if d = e then γ d^2 else 0) + cost M y θ σ * pair γ 2 d e +
      (if far y σ d e then γ d * γ e * av M (fun m ↦ |pairAt a d e n m|) else 0) := by
  by_cases hf : far y σ d e
  · rw [ite_eq_left hf]
    have h₀ : 0 ≤ (if d = e then γ d^2 else 0) + cost M y θ σ * pair γ 2 d e := by
      exact add_nonneg (by split <;> positivity)
        (mul_nonneg (by unfold cost; positivity) (pair_nn h₁ h₂ two_pos.le))
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (av_abs hM.le _))
      (mul_nonneg h₁ h₂)).trans (le_add_of_nonneg_left h₀)
  rw [ite_eq_right hf,add_zero]
  refine (mul_le_mul_of_nonneg_left (hd.near_bound he hu hf hM n)
    (mul_nonneg h₁ h₂)).trans_eq ?_
  unfold pair
  split_ifs with h
  · subst e;ring
  ring

theorem pointwise_bound (hg : ∀ d ∈ s, Good a d)
    (hu : ∀ d ∈ s, (d:ℝ) ≤ exp (θ*y)) (hM : 0 < M)
    (hγ : ∀ d ∈ s, 0 ≤ γ d) (n : ℕ) (σ : ℝ) :
    av M (fun m ↦ W a s γ (m*n)^2) ≤
      Gram.energy s γ + cost M y θ σ * pairSum s γ 2 + debt a s γ M y σ n := by
  simp only [W_square,av_sum,av_mul,Gram.energy,pairSum,debt,Finset.mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun d hd ↦ ?_
  rw [sum_filter]
  refine le_trans (sum_le_sum (fun e he ↦ combined (hg d hd) (hg e he)
    (hu d hd) hM (hγ d hd) (hγ e he) n σ)) ?_
  simp only [sum_add_distrib,sum_ite_eq,ite_eq_left hd]
  exact le_rfl

theorem debt_nn (hγ : ∀ d ∈ s, 0 ≤ γ d) (hM : 0 ≤ M) (a : ℤ) (y σ : ℝ) (n : ℕ) :
    0 ≤ debt a s γ M y σ n :=
  sum_nonneg fun d hd ↦ sum_nonneg fun e he ↦
    mul_nonneg (mul_nonneg (hγ d hd) (hγ e (mem_filter.mp he).1))
      (av_nn hM (fun _ _ ↦ abs_nonneg _))

theorem debt_bound (hg : ∀ d ∈ s, Good a d)
    (hu : ∀ d ∈ s, (d:ℝ) ≤ V) (hM : 0 < M)
    (hn : 0 < N) (hv : V^2 ≤ N) (hγ : ∀ d ∈ s, 0 ≤ γ d) (y σ : ℝ) :
    av N (debt a s γ M y σ) ≤ 6 * remote s γ y σ := by
  unfold debt
  simp only [av_sum,av_mul,remote,Finset.mul_sum]
  refine sum_le_sum fun d hd ↦ sum_le_sum fun e he ↦ ?_
  have he' := (mem_filter.mp he).1
  rw [av_swap]
  have h₀ := mul_nonneg (by positivity : 0 ≤ (2:ℝ)^Resonator.delta d e) (gcdKernel_nonneg d e)
  refine (mul_le_mul_of_nonneg_left
    ((av_mono hM.le (fun m _ ↦ (hg d hd).all_pairs (hg e he') (hu d hd) (hu e he') hn hv m)).trans
      (av_const hM _ (mul_nonneg (by norm_num) h₀)))
    (mul_nonneg (hγ d hd) (hγ e he'))).trans_eq ?_
  unfold pair
  ring

end
end
end ConductorCutoffs.Signs
