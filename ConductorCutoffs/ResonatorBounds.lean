module

public import ConductorCutoffs.ResonatorProduct

/-! # Finite upper and lower bounds for the resonator product -/

namespace ConductorCutoffs.Resonator
open Real Finset Filter Primes
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {s a b : Finset ℕ} {m n p : ℕ} {R : ℕ → ℝ} {y z : ℝ}
variable {η B C σ θ t A D ε : ℝ}

def gain (R : ℕ → ℝ) (p : ℕ) := 2*R p/√(p:ℝ)

def total (s : Finset ℕ) (R : ℕ → ℝ) := ∑ p ∈ s, gain R p

structure Weights (s : Finset ℕ) (R : ℕ → ℝ) : Prop where
  primes : Primal s
  nn : ∀ p ∈ s, 0 ≤ R p

theorem Weights.nonneg (h : Weights s R) (hn : n ∈ support s) :
    0 ≤ coeff s R n := coeff_nn h.primes h.nn hn

theorem Weights.pairs (h : Weights s R) (hm : m ∈ support s) (hn : n ∈ support s)
    (hz : 0 ≤ z) : 0 ≤ pair (coeff s R) z m n :=
  pair_nn (h.nonneg hm) (h.nonneg hn) hz

theorem Weights.gain_nn (h : Weights s R) (hp : p ∈ s) : 0 ≤ gain R p :=
  div_nonneg (mul_nonneg (by norm_num) (h.nn p hp)) (sqrt_nonneg _)

theorem Weights.total_nn (h : Weights s R) : 0 ≤ total s R :=
  sum_nonneg fun _ hp ↦ h.gain_nn hp

theorem Weights.upper (h : Weights s R) (hz : 0 ≤ z) :
    pairSum (support s) (coeff s R) z ≤ exp (z * total s R) := by
  rw [identity h.primes,total,Finset.mul_sum,exp_sum]
  refine prod_le_prod₀ (fun p hp ↦ by have := h.nn p hp; positivity) (fun p hp ↦ ?_)
  rw [add_comm]
  refine le_trans (add_le_add_left ?_ _) (add_one_le_exp _)
  have he : 2*z*R p/(√(p:ℝ)*(1+R p^2)) = z*gain R p / (1+R p^2) := by
    rw [← div_div]
    unfold gain
    ring
  rw [he]
  exact div_le_self (mul_nonneg hz (h.gain_nn hp)) (le_add_of_nonneg_right (sq_nonneg _))

theorem log_lower {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : v+u ≤ ε) :
    u/(1+ε) ≤ log (1+u/(1+v)) := by
  have hp : 0 < 1+v := by positivity
  have hq : 0 < 1+v+u := by positivity
  refine le_trans (div_le_div_of_nonneg_left hu hq
    (show 1+v+u ≤ 1+ε by linarith)) ?_
  refine le_trans (le_of_eq ?_) (one_sub_inv_le_log_of_pos
    (show 0 < 1+u/(1+v) by positivity))
  rw [show 1+u/(1+v) = (1+v+u)/(1+v) by field_simp,inv_div]
  field_simp
  ring

theorem Weights.lower (h : Weights s R) (hz : 0 ≤ z)
    (hs : ∀ p ∈ s, R p ^ 2 + z*gain R p ≤ ε) :
    exp (z*total s R/(1+ε)) ≤ pairSum (support s) (coeff s R) z := by
  rw [identity h.primes,total,Finset.mul_sum,Finset.sum_div,exp_sum]
  refine prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le) fun p hp ↦ ?_
  have hu := mul_nonneg hz (h.gain_nn hp)
  rw [show 2*z*R p/(√(p:ℝ)*(1+R p^2)) = z*gain R p / (1+R p^2) by rw [← div_div]; unfold gain; ring]
  exact (le_log_iff_exp_le (by positivity)).mp (log_lower hu (sq_nonneg _) (hs p hp))

/-- The gap can be penalized by an arbitrary nonnegative local weight. -/
theorem Weights.tilt_gap (h : Weights s R) {H : ℕ → ℝ} (hc : 1 ≤ C)
    (hh : ∀ p ∈ s, 0 ≤ H p ∧ H p ≤ C) :
    ∑ m ∈ support s, ∑ n ∈ support s,
      pair (coeff s R) 2 m n * (∏ p ∈ (gap m n).primeFactors, H p) ≤
      exp (2*C*total s R) := by
  have he := product h.primes R (fun _ ↦ 1) H 2
  simp only [deform,prod_const_one,mul_one] at he
  rw [he,total,Finset.mul_sum,exp_sum]
  refine prod_le_prod₀ (fun p hp ↦ by
    have := h.nn p hp
    have := (hh p hp).1
    unfold localTerm
    positivity) fun p hp ↦ ?_
  have hg := h.gain_nn hp
  have ha := mul_le_mul_of_nonneg_left (hh p hp).2 hg
  have hb := le_mul_of_one_le_right hg hc
  refine le_trans ?_ (add_one_le_exp _)
  rw [localTerm,mul_one,mul_one,div_le_iff₀ (by positivity : 0 < 1+R p ^ 2)]
  change 1 + R p ^ 2 + gain R p + gain R p * H p ≤ _
  linarith [show 0 ≤ C*gain R p * R p ^ 2 from mul_nonneg
    (mul_nonneg (zero_le_one.trans hc) hg) (sq_nonneg _)]

end
end
end ConductorCutoffs.Resonator
