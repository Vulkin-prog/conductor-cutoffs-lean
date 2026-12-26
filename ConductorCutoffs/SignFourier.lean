module

public import ConductorCutoffs.SignPower

/-! # Lemma 7.2. Truncation and both fixed-frequency Fourier estimates -/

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

structure Fourier (b : System y) (A c ζ : ℝ) : Prop where
  row : ∀ n ∈ box b.N, square b b.kept n ≤ A*y
  cost : av b.N (square b (rest b)) ≤ exp (-(c/2)*y)
  first : ∀ ξ, ∑ m ∈ b.T, ‖wave ξ m/(b.M:ℂ)‖^2 ≤ exp (-(4*ζ)*y)
  second : ∀ ξ, power b b.kept ξ ≤ exp (-(4*ζ)*y)

theorem Fourier.expectations (h : Fourier b A c ζ) :
    (∀ n ∈ box b.N, both b.T b.L (fun ω τ ↦ draw b b.kept ω τ n ^ 2) ≤ A*y) ∧
    both b.T b.L (fun ω τ ↦ av b.N
      (fun n ↦ (draw b b.row ω τ n - draw b b.kept ω τ n)^2)) ≤ exp (-(c/2)*y) ∧
    (∀ ξ, fair b.T (fun ω ↦ ‖ft b.M (left b.T ω) ξ‖^2) ≤ exp (-(4*ζ)*y)) ∧
    (∀ ξ, both b.T b.L (fun ω τ ↦ ‖ft b.N (draw b b.kept ω τ) ξ‖^2) ≤
      exp (-(4*ζ)*y)) := by
  have ht : b.T ⊆ box b.M := fun _ h ↦ (first_mem h).1
  simp only [draw_sq,draw_sub,both_av,ft_left ht,linear_sq,ft_draw_sq]
  exact ⟨h.row,h.cost,h.first,h.second⟩

theorem fourier (P : Classes ι) (hθ : θ < 1) (_hk : 0 < κ) (hc : 0 < c) :
    ∃ ζ, 0 < ζ ∧ ζ < 1 ∧ ∀ᶠ y : ℝ in atTop, ∀ {b : System y}, Frame P θ κ c b →
      Fourier b (3*spike θ κ) c ζ := by
  let ε := (1-θ)/4
  have he : 0 < ε := by unfold ε; linarith
  let ζ := min 1 (min ε (c/2))/10
  have hz : 0 < ζ := by unfold ζ; positivity
  have hh : 4*ζ < 1 ∧ 4*ζ < 2*ε ∧ 4*ζ < c/2 := by
    have hu := min_le_right (1:ℝ) (min ε (c/2))
    unfold ζ
    constructor
    · linarith [min_le_left (1:ℝ) (min ε (c/2))]
    constructor
    · linarith [hu.trans (min_le_left ..)]
    · linarith [hu.trans (min_le_right ..)]
  refine ⟨ζ,hz,by linarith [hh.1],?_⟩
  filter_upwards [hit_scale hθ,tendsto_log_atTop.eventually (eventually_ge_atTop (Real.log 2/ε)),
    poly_small (18*spike θ κ) 0 1 (half_pos hc),
    const_small 2 (sub_pos.mpr hh.1),const_small 288 (sub_pos.mpr hh.2.1),
    const_small 8 (sub_pos.mpr hh.2.2)] with y ht hd ht' hf ha he' b H
  simp only [rpow_one,zero_mul,exp_zero,mul_one] at ht'
  have hu : av b.N (square b (rest b)) ≤ exp (-(c/2)*y) :=
    (H.removed ht).trans ((mul_le_mul_of_nonneg_right ht' (exp_pos _).le).trans_eq
      (by rw [← exp_add]; ring_nf))
  refine ⟨fun _ hn ↦ (H.rows ht hn).1,hu,fun ξ ↦ (left_power H ξ).trans ?_,
    fun ξ ↦ (power_kept b ξ).trans ?_⟩
  · rw [div_le_iff₀ H.mp]
    exact hf.trans (by
      rw [show (1-4*ζ)*y = -(4*ζ)*y+y by ring,exp_add]
      exact mul_le_mul_of_nonneg_left H.middle (exp_pos _).le)
  · have hs := mul_le_mul_of_nonneg_right ha (exp_pos ((2*ε-(1-θ))*y)).le
    have hr := mul_le_mul_of_nonneg_right he' (exp_pos (-(c/2)*y)).le
    rw [← exp_add,show (2*ε-4*ζ)*y+(2*ε-(1-θ))*y = -(4*ζ)*y by unfold ε; ring] at hs
    rw [← exp_add,show (c/2-4*ζ)*y+-(c/2)*y = -(4*ζ)*y by ring] at hr
    linarith [power_row H he hd ξ]

end
end
end ConductorCutoffs.Signs
