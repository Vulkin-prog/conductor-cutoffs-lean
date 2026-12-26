module

public import ConductorCutoffs.WaveGrid
public import ConductorCutoffs.SignSelect

/-! # Uniform moment thresholds for a real grid and all entries -/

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

def order (y : ℝ) := ⌈200*y⌉₊
def gate (A : ℝ) := exp 1 * 6432 * √A
def cap (A y : ℝ) := gate A * y * √y
def penalty (y T x : ℝ) := x^(2*order y)/(T^2)^order y

theorem gate_pos (ha : 0 < A) : 0 < gate A := by unfold gate;positivity
theorem cap_pos (ha : 0 < A) (hy : 0 < y) : 0 < cap A y := by unfold cap;have := gate_pos ha;positivity

theorem penalty_nn (y T x : ℝ) : 0 ≤ penalty y T x := by
  rw [penalty,pow_mul]
  positivity

theorem pass (hh : 0 < K) (hp : penalty y K u < 1) : |u| ≤ K := by
  by_contra! h
  rw [penalty,pow_mul] at hp
  exact hp.not_ge ((one_le_div (by positivity)).mpr (pow_le_pow_left₀ (sq_nonneg _)
    (by simpa using pow_le_pow_left₀ hh.le h.le 2) _))

theorem enough (hy : 1 ≤ y) : 0 < order y ∧
    1 ≤ 32*(order y:ℝ) ∧ 32*(order y:ℝ) ≤ 6432*y := by
  have he : 200*y ≤ (order y:ℝ) := Nat.le_ceil _
  have hs : (order y:ℝ) < 200*y+1 := Nat.ceil_lt_add_one (by linarith)
  exact ⟨by exact_mod_cast (show (0:ℝ)<order y by linarith),by linarith,by linarith⟩

theorem attenuation {X : ℝ} (hh : 0 < K) (hu : 0 ≤ u)
    (ha : X ≤ u^order y) (hb : exp 1*u ≤ K^2) :
    X / (K^2)^order y ≤ exp (-(200*y)) := by
  have hw : u ≤ exp (-1) * K^2 := by rw [exp_neg,← div_eq_inv_mul,le_div_iff₀ (exp_pos _)]; linarith
  calc
    _ ≤ (exp (-1)*K^2)^order y / (K^2)^order y :=
      div_le_div_of_nonneg_right (ha.trans (pow_le_pow_left₀ hu hw _)) (by positivity)
    _ = exp ((order y:ℝ)*(-1)) := by rw [mul_pow,mul_div_cancel_right₀ _ (by positivity),exp_natCast_mul]
    _ ≤ _ := exp_le_exp.mpr (by linarith [show 200*y ≤ (order y:ℝ) from Nat.le_ceil _])

theorem cap_cost (ha : 0 < A) (hy : 1 ≤ y) :
    exp 1*((32*(order y:ℝ))^2*(A*y)) ≤ cap A y ^2 := by
  have hu := zero_lt_one.trans_le hy
  rw [cap,gate]
  simp only [mul_pow,sq_sqrt ha.le,sq_sqrt hu.le]
  have hw := (enough hy).2.2
  calc
    _ ≤ (exp 1)^2 * ((6432*y)^2*(A*y)) := by
      have hh : exp 1 ≤ (exp 1)^2 := le_self_pow₀ (one_le_exp_iff.mpr zero_le_one) (by decide)
      rw [← mul_pow (32:ℝ)]
      gcongr
    _ = _ := by ring

structure Threshold (y A ζ : ℝ) : Prop where
  ypos : 1 ≤ y
  positive : 0 < A
  small : ζ ≤ 1/8
  fine : 8*Real.pi ≤ exp ((17-ζ)*y)
  tiny : exp 1 * (6432*y)^2 ≤ exp (2*ζ*y)
  many : 2 ≤ exp ((1-4*ζ)*y)
  large : 1 ≤ cap A y
  top : cap A y ≤ exp y
  room : 6 ≤ exp (80*y)
  cost : 2*exp (3*y)*(A*y) ≤ exp (6*y)

theorem threshold (ha : 0 < A) (hz : 0 < ζ) (hz' : ζ ≤ 1/8) :
    ∀ᶠ y : ℝ in atTop, Threshold y A ζ := by
  have hg := gate_pos ha
  filter_upwards [eventually_ge_atTop 1,const_small (8*Real.pi) (show 0 < 17-ζ by linarith),
    poly_small (exp 1 * 6432^2) 0 2 (show 0 < 2*ζ by positivity),
    const_small 2 (show 0 < 1-4*ζ by linarith),eventually_ge_atTop (1/gate A),
    poly_small (gate A) 0 2 one_pos,const_small 6 (by norm_num : (0:ℝ) < 80),
    poly_small (2*A) 0 1 (by norm_num : (0:ℝ)<3)] with y hy hf ht hm hl h₁ h₂ h₃
  have hp := zero_lt_one.trans_le hy
  simp only [rpow_one,rpow_two,zero_mul,exp_zero,mul_one,one_mul] at ht h₁ h₃
  refine ⟨hy,ha,hz',hf,by linarith,hm,?_,?_,h₂,?_⟩
  · have hs : 1 ≤ √y := by simpa using sqrt_le_sqrt hy
    exact (by linarith [(div_le_iff₀ hg).mp hl] : 1 ≤ gate A*y).trans (le_mul_of_one_le_right (by positivity) hs)
  · have hs : √y ≤ y := (sqrt_le_iff).mpr ⟨hp.le,by nlinarith⟩
    exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ gate A*y)).trans (by linarith)
  · rw [show 6*y=3*y+3*y by ring,exp_add]
    linarith [mul_le_mul_of_nonneg_left h₃ (exp_pos (3*y)).le]

theorem Threshold.ft_cost (h : Threshold y A ζ) (hx : 0 ≤ X) (hu : X ≤ exp (-(4*ζ)*y)) :
    exp 1*((32*(order y:ℝ))^2*X) ≤ exp (-ζ*y)^2 := by
  have hw := (enough h.ypos).2.2
  calc
    _ ≤ exp 1*((6432*y)^2*X) := by gcongr
    _ ≤ exp (2*ζ*y)*exp (-(4*ζ)*y) := by
      rw [← mul_assoc]
      exact mul_le_mul h.tiny hu hx (exp_pos _).le
    _ = _ := by rw [sq,← exp_add,← exp_add]; ring_nf

theorem Threshold.linear_cost (h : Threshold y A ζ) (hx : 0 ≤ X)
    (hu : X ≤ exp (-(4*ζ)*y)) : exp 1 * (32*(order y:ℝ)*X) ≤ exp (-ζ*y)^2 := by
  have hw := le_self_pow₀ (enough h.ypos).2.1 (by decide : 2 ≠ (0:ℕ))
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hx) (exp_pos _).le)
    (h.ft_cost hx hu)

theorem Threshold.inverse (h : Threshold y A ζ) (hx : exp y ≤ X) :
    2/X ≤ exp (-(4*ζ)*y) := by
  rw [div_le_iff₀ ((exp_pos _).trans_le hx)]
  exact h.many.trans (by
    rw [show (1-4*ζ)*y=-(4*ζ)*y+y by ring,exp_add]
    exact mul_le_mul_of_nonneg_left hx (exp_pos _).le)

theorem Threshold.pay (h : Threshold y A ζ) :
    2*exp (2*y)*exp (-(200*y)) +
       2*exp (20*y)*exp (-(200*y)) + 2*exp (20*y)*exp (-(200*y)) ≤ exp (-(100*y)) := by
  have hw := h.ypos
  have hh : exp (2*y) ≤ exp (20*y) := exp_le_exp.mpr (by linarith)
  have he : 6*exp (20*y)*exp (-(200*y)) ≤ exp (-(100*y)) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.room (exp_pos _).le)
      (exp_pos _).le).trans_eq (by rw [← exp_add,← exp_add];ring_nf)
  linarith [mul_le_mul_of_nonneg_right hh (exp_pos (-(200*y))).le]

end
end
end ConductorCutoffs.Signs
