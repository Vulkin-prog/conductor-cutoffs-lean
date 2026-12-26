module

public import ConductorCutoffs.SignTransfer

/-! # From the mean and the maximum to a lower bound for the input norm -/

namespace ConductorCutoffs.Signs
open Real Finset Filter ArithmeticFunction PrimeVariance
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {d e f g j k l m n p q r x z : ℕ} {a : ℤ} {X Y M N V Q D : ℝ}
open FreeNumerator Resonator Primes
variable {F G : ℕ → ℝ} {y B θ σ η K c A r' : ℝ} {s : Finset ℕ} {γ : ℕ → ℝ}
variable {ι : Type*} {P : Classes ι}
variable {L T : Finset ℕ} {u v w δ ε ρ κ : ℝ} {a₀ : ℕ}
variable {b : System y} {ξ : ℝ}
open Cube
variable {R : ℕ → ℕ → ℕ → ℝ} {β : ℕ → ℝ} {ω τ : Sample}
variable {ζ : ℝ}
variable {α : ℕ → ℝ}
variable {J : Finset ℕ} {u₁ v₁ : ℕ → ℝ} {w₁ W₁ : ℝ} {p' : ℝ}
variable {wgt Z Y₁ : ℕ → ℝ} {a₁ a₂ : ℝ}
variable {p₀ : ℝ}
open FreeNumerator.Conduct
variable {C : ℝ} {z : FreeNumerator.Conduct.Data} {U : Region}
variable {t R₀ R₁ : ℝ}

theorem power_le (h : 0 ≤ u) (hu : u ≤ v) (hp : 0 < p₀) (hp' : p₀ ≤ 2) :
    u ≤ (√u)^p₀ * v^(1-p₀/2) := by
  rw [Real.sqrt_eq_rpow,← rpow_mul h,show (1:ℝ)/2*p₀=p₀/2 by ring]
  have h₁ : 0 ≤ 1 - p₀/2 := by linarith
  calc
    u = u^(p₀/2) * u^(1-p₀/2) := by
      rw [← rpow_add_of_nonneg h (by positivity) h₁,show p₀/2 + (1 - p₀/2) = 1 by ring,Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h hu h₁) (by positivity)

theorem mean_to_norm (hQ : 0 < Q) (hp : 0 < p₀) (hp' : p₀ ≤ 2)
    (hu : 0 ≤ u) (hv : 0 < v) (hF : ∀ i ∈ T, 0 ≤ F i) (h : ∀ i ∈ T, F i ≤ v)
    (hm : u^p₀ * v^(1-p₀/2) ≤ (∑ i ∈ T, F i)/Q) :
    u ≤ lp T Q p₀ (fun i ↦ √(F i)) := by
  have he := div_le_div_of_nonneg_right
    (sum_le_sum (fun i hi ↦ power_le (hF i hi) (h i hi) hp hp')) hQ.le
  rw [← sum_mul,mul_div_right_comm] at he
  rw [lp,← Real.rpow_le_rpow_iff (z := p₀) hu (by
    exact Real.rpow_nonneg (div_nonneg (sum_nonneg fun _ _ ↦ by positivity) hQ.le) _) hp,
    Real.rpow_inv_rpow (div_nonneg (sum_nonneg fun _ _ ↦ by positivity) hQ.le) hp.ne']
  exact le_of_mul_le_mul_right (hm.trans he) (by positivity)

theorem power_small (K : ℝ) (k : ℕ) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, K*y^k ≤ exp (ε*S y) := by
  filter_upwards [Tilted.power_small one_pos k (show 0 < ε/2 by linarith),
    S_top.eventually (const_small K (show 0 < ε/2 by linarith)),
    eventually_ge_atTop (0:ℝ)] with y h h' hy
  rw [one_mul] at h
  exact (mul_le_mul h' h (by positivity) (exp_pos _).le).trans_eq (by rw [← exp_add];ring_nf)

theorem power_order (t : ℝ) : Tendsto (Transition.r t) atTop (𝓝 1) := by
  unfold Transition.r
  simpa only [add_zero,inv_one] using
    ((tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := t)).div_atTop H_top)).inv₀ (by norm_num)

theorem order_range (ht : 0 ≤ t) :
    ∀ᶠ y : ℝ in atTop, 1 ≤ Transition.exponent t y ∧ Transition.exponent t y ≤ 2 := by
  filter_upwards [(power_order t).eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    eventually_gt_atTop 1] with y hh hy
  rw [Transition.exponent_eq]
  change 1/2 < Transition.r t y at hh
  constructor <;> linarith [Transition.r_le hy ht]

theorem price (ht : 0 ≤ t) (hC : 0 < C) (h : R₀ + t*A < R₁) :
    ∀ᶠ y : ℝ in atTop, exp (R₀*S y/2)^(Transition.exponent t y) *
      exp (A*y)^(1-Transition.exponent t y/2) ≤ C/y^3 * exp (R₁*S y) := by
  obtain ⟨z,hz,hz'⟩ := exists_between h
  have hh : Tendsto (fun y ↦ (R₀+t*A)*Transition.r t y) atTop (𝓝 (R₀+t*A)) := by
    simpa using (power_order t).const_mul (R₀+t*A)
  filter_upwards [hh.eventually (gt_mem_nhds hz),
    power_small C⁻¹ 3 (sub_pos.mpr hz'),eventually_gt_atTop 1] with y hu hv hy
  have hh' := S_pos hy
  have hyp := zero_lt_one.trans hy
  change (R₀+t*A)*Transition.r t y < z at hu
  rw [Transition.exponent_eq,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    ← exp_mul,← exp_mul,← exp_add]
  calc
    _ = exp (((R₀+t*A)*Transition.r t y)*S y) := by
      rw [mul_assoc A,Transition.r_mul hy ht]
      ring_nf
    _ ≤ exp (z*S y) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu.le hh'.le)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      rw [sub_mul,exp_sub,le_div_iff₀ (exp_pos _),inv_mul_eq_div,div_mul_eq_mul_div,
        div_le_iff₀ hC] at hv
      linarith

end
end
end ConductorCutoffs.Signs
