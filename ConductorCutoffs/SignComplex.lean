module

public import ConductorCutoffs.SignMoments

/-! # Even moments of complex linear forms with biased signs -/

namespace ConductorCutoffs.Cube
open Real Finset Filter
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {s t x z : Finset ℕ} {u v : ℕ → ℝ} {i j r : ℕ}
variable {α β : Type*}

def diff (s : Finset ℕ) (u : ℕ → ℝ) (b : ℕ → ℂ) (x : Sample) :=
  ∑ i ∈ s, b i * ((bit x i - u i : ℝ):ℂ)

theorem diff_re (s : Finset ℕ) (u : ℕ → ℝ) (b : ℕ → ℂ) (x : Sample) :
    (diff s u b x).re = centered s u (fun i ↦ (b i).re) x := by
  simp only [diff,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,centered]

theorem diff_im (s : Finset ℕ) (u : ℕ → ℝ) (b : ℕ → ℂ) (x : Sample) :
    (diff s u b x).im = centered s u (fun i ↦ (b i).im) x := by
  simp only [diff,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    zero_add,centered]

theorem split_complex (z : ℂ) (r : ℕ) :
    ‖z‖^(2*r) ≤ 2^r * (z.re^(2*r) + z.im^(2*r)) := by
  rw [pow_mul,complex_sq,pow_mul,pow_mul]
  have h₀ : 0 ≤ (z.re^2)^r := by positivity
  have h₁ : 0 ≤ (z.im^2)^r := by positivity
  rcases le_total (z.re^2) (z.im^2) with h|h
  · refine (pow_le_pow_left₀ (by positivity) (show z.re^2+z.im^2 ≤ 2*z.im^2 by linarith) r).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h₀) (by positivity)
  refine (pow_le_pow_left₀ (by positivity) (show z.re^2+z.im^2 ≤ 2*z.re^2 by linarith) r).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h₁) (by positivity)

theorem Legal.complex_moment (h : Legal s u) (b : ℕ → ℂ) (hr : 0 < r) :
    E s u (fun x ↦ ‖diff s u b x‖ ^ (2*r)) ≤ (32*r*(∑ i ∈ s, ‖b i‖^2))^r := by
  let V := ∑ i ∈ s, ‖b i‖^2
  have hv : 0 ≤ V := sum_nonneg fun _ _ ↦ sq_nonneg _
  have aux (c : ℕ → ℝ) (hc : ∀ i, c i ^ 2 ≤ ‖b i‖^2) :
      E s u (fun x ↦ centered s u c x ^ (2*r)) ≤ (8*r*V)^r :=
    (h.moment c r).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hc i) (by positivity)) _)
  refine (h.mono (fun x _ ↦ split_complex (diff s u b x) r)).trans ?_
  simp only [diff_re,diff_im,E_mul,E_add]
  have hx := aux (fun i ↦ (b i).re) (fun i ↦ by rw [complex_sq];exact le_add_of_nonneg_right (sq_nonneg _))
  have hy := aux (fun i ↦ (b i).im) (fun i ↦ by rw [complex_sq];exact le_add_of_nonneg_left (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left (add_le_add hx hy) (by positivity : 0 ≤ (2:ℝ)^r)).trans ?_
  rw [← two_mul,show 32*r*(∑ i ∈ s, ‖b i‖^2) = 2*(2*(8*r*V)) by unfold V;ring,
    mul_pow (2:ℝ),mul_pow (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) hr.ne') (by positivity)) (by positivity)

theorem linear_moment (s : Finset ℕ) (b : ℕ → ℂ) (hr : 0 < r) :
    fair s (fun x ↦ ‖linear s b x‖^(2*r)) ≤ (32*r*(∑ i ∈ s, ‖b i‖^2))^r := by
  simpa only [diff,Pi.zero_apply,sub_zero,linear,fair] using
    (legal_zero s).complex_moment b hr

end
end
end ConductorCutoffs.Cube
