module

public import ConductorCutoffs.PrimitiveDebt

/-! # Uniform absorption of the close-pair error -/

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

theorem scale_small (K : ℝ) (hc : 0 < c) : ∀ᶠ y : ℝ in atTop, K*S y ≤ c*y := by
  filter_upwards [eventually_gt_atTop 1,H_top.eventually (eventually_ge_atTop (K/c))]
    with y hy hh
  have hh' := (div_le_iff₀ hc).mp hh
  calc
    _ ≤ H y * c * S y := mul_le_mul_of_nonneg_right hh' (S_pos hy).le
    _ = _ := by conv_rhs => rw [← SH hy]
                ring

theorem poly_small (u K A : ℝ) (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, u*y^A*exp (K*S y) ≤ exp (c*y) := by
  have hu : 0 < |u|+1 := by positivity
  have hd := half_pos hc
  filter_upwards [eventually_gt_atTop 1,
    Primes.power_small A hd one_pos hu,scale_small K hd] with y hy hh hs
  rw [one_mul,lt_div_iff₀ hu,mul_comm (y^A)] at hh
  have h₀ := zero_lt_one.trans hy
  have hv := (mul_le_mul_of_nonneg_right ((le_abs_self u).trans (lt_add_one _).le)
    (rpow_nonneg h₀.le A)).trans hh.le
  exact (mul_le_mul hv (exp_le_exp.mpr hs) (exp_pos _).le (exp_pos _).le).trans_eq (by
    rw [← exp_add];ring_nf)

theorem const_small (u : ℝ) (hc : 0 < c) : ∀ᶠ y : ℝ in atTop, u ≤ exp (c*y) :=
  (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).eventually (eventually_ge_atTop _)

theorem scalar_small (u K : ℝ) (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, u*exp (K*S y) ≤ exp (c*y) := by
  simpa using poly_small u K 0 hc

theorem cost_small (h : θ+σ < 1) (K : ℝ) : ∀ᶠ y : ℝ in atTop,
    ∀ {M : ℝ}, exp y ≤ M → cost M y θ σ * exp (K*S y) ≤ 1 := by
  filter_upwards [scalar_small 2 K (sub_pos.mpr h)] with y hy M hM
  have hm := (exp_pos _).trans_le hM
  rw [cost,div_mul_eq_mul_div,div_le_one hm]
  rw [sub_mul,one_mul,exp_sub,le_div_iff₀ (exp_pos _)] at hy
  linarith

theorem Good.of_factors (ha : a ≠ 0) (hy : 2 ≤ y) (hu : (a.natAbs:ℝ) ≤ y)
    (hd : Squarefree d) (hp : ∀ p ∈ d.primeFactors, y < p) : Good a d := by
  have hh := Nat.pos_of_ne_zero hd.ne_zero
  exact ⟨hd,(small_coprime (by decide : 0 < 2) (by simpa using hy) hp hh).symm,
    small_coprime (Int.natAbs_pos.mpr ha) hu hp hh⟩

end
end
end ConductorCutoffs.Signs
