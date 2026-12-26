module

public import ConductorCutoffs.ResonatorBounds

/-! # Exponential tilts by additive functions on one of the two indices -/

namespace ConductorCutoffs.Resonator
open Real Finset Filter Primes
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {s a b : Finset ℕ} {m n p : ℕ} {R : ℕ → ℝ} {y z : ℝ}
variable {η B C σ θ t A D ε : ℝ}

def test (f : ℕ → ℝ) (m : ℕ) := ∑ p ∈ m.primeFactors, f p

def mean (s : Finset ℕ) (R f : ℕ → ℝ) := ∑ p ∈ s, R p ^ 2 * f p

def size (s : Finset ℕ) (R : ℕ → ℝ) := ∑ p ∈ s, R p ^ 2

theorem exponential_local {v u x : ℝ} (hv : 0 ≤ v) (hu : 0 ≤ u)
    (ht : t ≤ 1) (hx : |x| ≤ t) (h : v ≤ t^2) :
    (1+v*exp x+u*exp x+u)/(1+v) ≤ exp (x*v+2*t^2*v+4*u) := by
  have he := (abs_le.mp (abs_exp_sub_one_sub_id_le (hx.trans ht))).2
  have h₀ := abs_nonneg x
  have h₁ := abs_le.mp (hx.trans ht)
  have h₂ : x^2 ≤ t^2 := by simpa using pow_le_pow_left₀ h₀ hx 2
  have h₃ : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ (h₀.trans hx) ht 2
  have he' : exp x ≤ 3 := by linarith
  refine le_trans ?_ (add_one_le_exp _)
  rw [div_le_iff₀ (by positivity : 0 < 1+v)]
  linarith only [mul_le_mul_of_nonneg_left he' hu,
    mul_le_mul_of_nonneg_left (show exp x ≤ 1+x+t^2 by linarith) hv,
    mul_le_mul_of_nonneg_right h hv, mul_le_mul_of_nonneg_right h₁.1 (sq_nonneg v),
    mul_nonneg (sq_nonneg t) (sq_nonneg v), mul_nonneg hu hv]

theorem Weights.test_local (h : Weights s R) (hp : p ∈ s)
    (ht : t ≤ 1) {f : ℕ → ℝ} (hf : |t*f p| ≤ t) (hr : R p^2 ≤ t^2) :
    localTerm R 1 (fun i ↦ exp (t*f i)) (fun _ ↦ 1) p ≤
      exp (t*(R p^2*f p)+2*t^2*R p^2+2*gain R p) := by
  have hg := div_nonneg (h.nn p hp) (sqrt_nonneg (p:ℝ))
  rw [localTerm,one_mul,mul_one]
  refine (exponential_local (sq_nonneg _) hg ht hf hr).trans_eq ?_
  unfold gain
  ring_nf

theorem Weights.exponential (h : Weights s R) {f : ℕ → ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hf : ∀ p ∈ s, |f p| ≤ 1) (hr : ∀ p ∈ s, R p^2 ≤ t^2) :
    ∑ m ∈ support s, ∑ n ∈ support s,
      pair (coeff s R) 1 m n * exp (t * test f m) ≤
        exp (t*mean s R f+2*t^2*size s R+2*total s R) := by
  have he := product h.primes R (fun p ↦ exp (t*f p)) (fun _ ↦ 1) 1
  simp only [deform,prod_const_one,mul_one,← exp_sum,← Finset.mul_sum] at he
  unfold test mean size total
  rw [he,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib,← sum_add_distrib,exp_sum]
  refine prod_le_prod₀ (fun p hp ↦ by
    have := h.nn p hp
    unfold localTerm
    positivity) fun p hp ↦ h.test_local hp ht' ?_ (hr p hp)
  rw [abs_mul,abs_of_nonneg ht]
  exact mul_le_of_le_one_right ht (hf p hp)

end
end
end ConductorCutoffs.Resonator
