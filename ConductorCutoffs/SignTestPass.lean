module

public import ConductorCutoffs.SignTestBounds

/-! # Extending good choices from the grid and bounding every realization -/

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

theorem left_ok (s : Finset ℕ) (ω : Sample) (m : ℕ) : |left s ω m| ≤ 1 := by
  by_cases hm : m ∈ s <;> simp [left,hm,bit_abs]

theorem Frame.N_large (h : Frame P θ κ c b) : exp y ≤ b.N :=
  le_self_pow₀ (one_le_exp_iff.mpr h.yp.le) (by decide : (2:ℕ) ≠ 0)

theorem Threshold.grid_ok (h : Threshold y A ζ)
    (hx : 0 < X) (hu : X ≤ exp (2*y)) (hα : ∀ n ∈ box X, |α n| ≤ exp y)
    (ht : checkGrid y ζ X α < 1) : Quiet X α (2 * exp (-ζ*y)) := by
  refine quiet_of_grid hx hu hα h.fine fun k hk ↦ ?_
  have hw := (single_le_sum (f := fun i ↦ penalty y (exp (-ζ*y)) ‖ft X α (freq y i)‖)
    (fun _ _ ↦ penalty_nn ..) hk).trans_lt ht
  simpa only [abs_of_nonneg (norm_nonneg _)] using pass (exp_pos _) hw

theorem Threshold.test_ok (h : Threshold y A ζ) (f : Frame P θ κ c b)
    (hc : checkTest b A ζ ω τ < 1) :
    (∀ n ∈ box b.N, |draw b b.kept ω τ n| ≤ cap A y) ∧
    Quiet b.M (left b.T ω) (2*exp (-ζ*y)) ∧
    Quiet b.N (draw b b.kept ω τ) (2*exp (-ζ*y)) := by
  have ha := checkGrid_nn y ζ b.M (left b.T ω)
  have hb := checkGrid_nn y ζ b.N (draw b b.kept ω τ)
  have hw : 0 ≤ ∑ n ∈ box b.N, penalty y (cap A y) (draw b b.kept ω τ n) :=
    sum_nonneg fun _ _ ↦ penalty_nn ..
  unfold checkTest at hc
  have he (n : ℕ) (hn : n ∈ box b.N) : |draw b b.kept ω τ n| ≤ cap A y := by
    refine pass (y := y) (cap_pos h.positive f.yp) ?_
    have hl := single_le_sum (f := fun i ↦ penalty y (cap A y) (draw b b.kept ω τ i))
      (fun _ _ ↦ penalty_nn ..) hn
    linarith
  exact ⟨he,h.grid_ok f.mp f.top (fun m _ ↦ (left_ok ..).trans
    (one_le_exp_iff.mpr f.yp.le)) (by linarith),
    h.grid_ok f.np f.N_eq.le (fun n hn ↦ (he n hn).trans h.top) (by linarith)⟩

theorem draw_bound (b : System y) (R : ℕ → ℕ → ℕ → ℝ) (ω τ : Sample) (n : ℕ) :
    draw b R ω τ n ^ 2 ≤ b.count * ((b.T.card:ℝ) * square b R n) := by
  have hh (t : Finset ℕ) (z : Sample) (F : ℕ → ℝ) :
      (∑ i ∈ t, F i * bit z i)^2 ≤ (t.card:ℝ) * ∑ i ∈ t, F i^2 := by
    simpa only [bit_sq,sum_const,nsmul_eq_mul,mul_one,one_mul,mul_comm (t.card:ℝ)] using
      sum_mul_sq_le_sq_mul_sq t F (bit z)
  refine (hh b.L τ (fun l ↦ ∑ m ∈ b.T, R l m n * bit ω m)).trans ?_
  unfold square
  rw [mul_sum (a := (b.T.card:ℝ))]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun l _ ↦ hh b.T ω (fun m ↦ R l m n))
    (Nat.cast_nonneg _)

theorem Threshold.draw_top (h : Threshold y A ζ) (f : Frame P θ κ c b) (H : Fourier b A c ζ)
    (ω τ : Sample) (hn : n ∈ box b.N) : |draw b b.kept ω τ n| ≤ exp (3*y) := by
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [sq_abs, sq (exp _),← exp_add,show 3*y+3*y=6*y by ring]
  refine (draw_bound ..).trans (le_trans ?_ h.cost)
  rw [← mul_assoc]
  refine mul_le_mul ?_ (H.row n hn) (square_nn ..) (by positivity)
  have he := f.Tcard.trans (mul_le_mul_of_nonneg_left f.top two_pos.le)
  exact (mul_le_mul f.Lcard he (Nat.cast_nonneg _) (exp_pos _).le).trans_eq (by
    rw [show 3*y=y+2*y by ring,exp_add];ring)

end
end
end ConductorCutoffs.Signs
