module

public import ConductorCutoffs.TiltedBoundary
public import ConductorCutoffs.ScarcityMean

/-! # Transfer from the tilted square to the moment at the boundary -/

namespace ConductorCutoffs.Transition
open Real Finset Filter FreeNumerator FreeNumerator.Conduct Primes Profiles
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] (P : Classes ι) {y Q t p ε δ R : ℝ} {T : Finset ℕ}
    {z : Data} {u : Region}

def r (t y : ℝ) := (1+t/H y)⁻¹

def exponent (t y : ℝ) := 2/(1+t/H y)

def moment (T : Finset ℕ) (Q p : ℝ) (Z : ℕ → ℝ) :=
  ((∑ q ∈ T, (Z q)^p)/Q) ^ (2/p)

theorem r_pos (hy : 1 < y) (ht : 0 ≤ t) : 0 < r t y :=
  inv_pos.mpr (by have := H_pos hy; positivity)

theorem r_le (hy : 1 < y) (ht : 0 ≤ t) : r t y ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (div_nonneg ht (H_pos hy).le))

theorem exponent_eq (t y : ℝ) : exponent t y = 2*r t y :=
  div_eq_mul_inv _ _

theorem r_mul (hy : 1 < y) (ht : 0 ≤ t) :
    y * (1-r t y) = t * S y * r t y := by
  have hh := H_pos hy
  have hp : 0 < 1+t/H y := by positivity
  unfold r
  field_simp
  nlinarith [congrArg (t * ·) (SH hy)]

theorem holder {f g : ℕ → ℝ} {s : ℝ} (hf : ∀ i ∈ T, 0 ≤ f i) (hg : ∀ i ∈ T, 0 ≤ g i)
    (hs : 0 < s) (hs' : s ≤ 1) :
    ∑ i ∈ T, (f i)^s * (g i)^(1-s) ≤ (∑ i ∈ T, f i)^s * (∑ i ∈ T, g i)^(1-s) := by
  rcases hs'.eq_or_lt with h|h
  · subst s; simp
  exact mixed_sum T f g hf hg hs h

/-- A single Hölder step uses the full exponential moment of the multiplicity.
It includes the endpoint t = 0. -/
theorem interpolate (hy : 1 < y) (ht : 0 ≤ t) (hq : 0 < Q)
    {Z m : ℕ → ℝ} (hz : ∀ i ∈ T, 0 ≤ Z i)
    (hf : ∑ q ∈ T, exp (-(1-δ)*t*S y*m q) * (Z q)^2 ≤ Q * exp (R*S y))
    (hg : ∑ q ∈ T, exp ((1-δ)*y*m q) ≤ Q * exp (ε*y)) :
    moment T Q (exponent t y) Z ≤ exp ((R+t*ε)*S y) := by
  let f (q : ℕ) := exp (-(1-δ)*t*S y*m q) * (Z q)^2
  let g (q : ℕ) := exp ((1-δ)*y*m q)
  have hn : ∀ i ∈ T, 0 ≤ f i := fun i _ ↦ mul_nonneg (exp_pos _).le (sq_nonneg _)
  have hn' : ∀ i ∈ T, 0 ≤ g i := fun i _ ↦ (exp_pos _).le
  have hr := r_pos hy ht
  have hr' := r_le hy ht
  have ha := r_mul hy ht
  have he (q : ℕ) (h : q ∈ T) :
      (Z q)^(exponent t y) = (f q)^(r t y) * (g q)^(1-r t y) := by
    unfold f g
    rw [mul_rpow (exp_pos _).le (sq_nonneg _),mul_right_comm,
      ← exp_mul,← exp_mul,← exp_add]
    have hp : -(1-δ)*t*S y*m q*r t y+(1-δ)*y*m q*(1-r t y) = 0 := by
      linarith only [congrArg ((1-δ)*m q * ·) ha]
    rw [hp,exp_zero,one_mul,exponent_eq,rpow_mul (hz q h),rpow_two]
  have hi : (∑ q ∈ T, (Z q)^(exponent t y))/Q ≤ (exp ((R+t*ε)*S y))^(r t y) := by
    rw [sum_congr rfl he,div_le_iff₀ hq]
    refine (holder hn hn' hr hr').trans ?_
    refine (mul_le_mul (rpow_le_rpow (sum_nonneg hn) hf hr.le)
      (rpow_le_rpow (sum_nonneg hn') hg (sub_nonneg.mpr hr'))
      (rpow_nonneg (sum_nonneg hn') _) (by positivity)).trans_eq ?_
    rw [mul_rpow hq.le (exp_pos _).le,mul_rpow hq.le (exp_pos _).le,mul_mul_mul_comm,
      ← rpow_add hq,add_sub_cancel,rpow_one,mul_comm Q,← exp_mul,← exp_mul,← exp_mul,← exp_add]
    congr 2
    linarith only [congrArg (ε * ·) ha]
  have hn₀ := div_nonneg (sum_nonneg (s := T) (fun q h ↦ rpow_nonneg (hz q h) (exponent t y))) hq.le
  rw [moment,show 2/exponent t y = (r t y)⁻¹ by rw [exponent_eq]; field_simp]
  exact (rpow_le_rpow hn₀ hi (by positivity : 0 ≤ (r t y)⁻¹)).trans_eq
    (rpow_rpow_inv (exp_pos _).le hr.ne')

end
end
end ConductorCutoffs.Transition
