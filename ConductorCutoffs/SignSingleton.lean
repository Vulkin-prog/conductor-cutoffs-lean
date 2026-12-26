module

public import ConductorCutoffs.SignWitness

/-! # The zero profile and exact singleton resonator -/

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
open Profiles hiding pairing gap score
open Cells
variable {O : Set (Profile ι)} {ν : Profile ι} {J₀ : ℕ → Prop}

theorem singleton_choice (P : Classes ι) (hy : 1 < y) (hs : 0 < σ) :
    Chosen P y 2 (1/2) σ 1 0 0 1 1 1 {1} (fun _ ↦ 1) := by
  have hp := zero_lt_one.trans hy
  have hσ := one_le_exp_iff.mpr (mul_nonneg hs.le hp.le)
  have he := one_le_exp_iff.mpr (show 0 ≤ 1/2*y by positivity)
  have hw := one_le_exp_iff.mpr (S_pos hy).le
  have hn : near y σ 1 1 1 := by
    simpa [near,omega,Resonator.gap] using And.intro hσ (sq_nonneg (S y))
  have hf : ¬far y σ 1 1 := by simpa [far,Resonator.gap] using hσ
  refine ⟨singleton_nonempty _,⟨le_rfl,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num
  · simp
  · simpa using he
  · simp
  · simp [Classes.admissible,Nat.not_prime_one]
  · simp [Nat.not_prime_one]
  · simp
  · simp [Gram.energy]
  · simp
  · simpa [pairSum,pair,Resonator.delta,Resonator.gap,gcdKernel] using hw
  · simpa [remote,Finset.filter_singleton,hf] using (exp_pos (-(1:ℝ)*y)).le
  · simp [close,Finset.filter_singleton,hn,pair,gcdKernel]

theorem singleton_spread :
    ∀ᶠ y : ℝ in atTop, exp ((1-1/2)/2*y) < 3/5*exp ((1-1/2)*y) := by
  filter_upwards [const_small 2 (by norm_num : (0:ℝ)<(1-1/2)/2)] with y h
  have hh := mul_le_mul_of_nonneg_right h (exp_pos ((1-1/2)/2*y)).le
  rw [← exp_add,show (1-1/2)/2*y+(1-1/2)/2*y = (1-1/2)*y by ring] at hh
  linarith [exp_pos ((1-1/2)/2*y)]

theorem price_uniform (hC : 0 < C) (hA : 0 < A) :
    ∀ᶠ y : ℝ in atTop, ∀ {p : ℝ}, 1 ≤ p →
    (C/√A/(y^3*√y))^p * (A*y)^(1-p/2) ≤ C/y^3 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (C/√A),
    eventually_ge_atTop A⁻¹] with y hy hu ha p hp
  have ht := zero_lt_one.trans_le hy
  have hv : 1 ≤ A*y := by rw [mul_comm];exact (inv_le_iff_one_le_mul₀ hA).mp ha
  have hx : C/√A/(y^3*√y) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hu.trans ((le_self_pow₀ hy (by norm_num : (3:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_right (by positivity) (by simpa using sqrt_le_sqrt hy)))
  have he := rpow_le_rpow_of_exponent_ge (by positivity) hx hp
  rw [rpow_one] at he
  refine (mul_le_mul he (rpow_le_rpow_of_exponent_le hv (by linarith : 1-p/2 ≤ 1/2))
    (by positivity) (by positivity)).trans_eq ?_
  rw [← sqrt_eq_rpow,sqrt_mul hA.le]
  field_simp

theorem uniform_input (hC : 0 < C) :
    ∀ᶠ y : ℝ in atTop, exp (-(1:ℝ)*S y) ≤ C/(y^3*√y) := by
  filter_upwards [power_small C⁻¹ 4 one_pos,eventually_ge_atTop (1:ℝ)] with y h hy
  have ht := zero_lt_one.trans_le hy
  rw [neg_mul,one_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),div_mul_eq_mul_div,
    le_div_iff₀ (by positivity),one_mul]
  rw [one_mul,inv_mul_eq_div,div_le_iff₀ hC] at h
  have hh : √y ≤ y := (Real.sqrt_le_iff.mpr ⟨ht.le,by nlinarith⟩)
  exact (mul_le_mul_of_nonneg_left hh (pow_nonneg ht.le 3)).trans
    (by rw [← pow_succ,mul_comm C];exact h)

end
end
end ConductorCutoffs.Signs
