module

public import ConductorCutoffs.SignThreshold
public import ConductorCutoffs.SignFourier
public import ConductorCutoffs.FirstPrimes

/-! # The bad sign choices are controlled by explicit nonnegative moment sums -/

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

def checkGrid (y ζ X : ℝ) (α : ℕ → ℝ) :=
  ∑ k ∈ grid y, penalty y (exp (-ζ*y)) ‖ft X α (freq y k)‖

def checkTest (b : System y) (A ζ : ℝ) (ω τ : Sample) :=
  (∑ n ∈ box b.N, penalty y (cap A y) (draw b b.kept ω τ n)) +
    checkGrid y ζ b.M (left b.T ω) + checkGrid y ζ b.N (draw b b.kept ω τ)

theorem checkGrid_nn (y ζ X : ℝ) (α : ℕ → ℝ) : 0 ≤ checkGrid y ζ X α :=
  sum_nonneg fun _ _ ↦ penalty_nn ..

theorem checkTest_nn (b : System y) (A ζ : ℝ) (ω τ : Sample) :
    0 ≤ checkTest b A ζ ω τ :=
  add_nonneg (add_nonneg (sum_nonneg fun _ _ ↦ penalty_nn ..) (checkGrid_nn ..)) (checkGrid_nn ..)

theorem Threshold.entries (h : Threshold y A ζ) (H : Fourier b A c ζ)
    (hn : n ∈ box b.N) :
    both b.T b.L (fun ω τ ↦ penalty y (cap A y) (draw b b.kept ω τ n)) ≤ exp (-(200*y)) := by
  have hw := bilinear_moment b.T b.L (fun l m ↦ (b.kept l m n:ℂ)) (enough h.ypos).1
  have he (ω τ : Sample) :
      ‖Cube.bilinear b.T b.L (fun l m ↦ (b.kept l m n:ℂ)) ω τ‖ ^ (2*order y) =
      draw b b.kept ω τ n ^ (2*order y) := by
    rw [← draw_cast,Complex.norm_real,Real.norm_eq_abs,pow_mul,sq_abs,pow_mul]
  simp only [he,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hw
  simp only [penalty,both_div]
  refine attenuation (cap_pos h.positive (zero_lt_one.trans_le h.ypos))
    (mul_nonneg (sq_nonneg _) (square_nn b b.kept n)) hw ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (H.row n hn) (sq_nonneg _))
    (exp_pos _).le).trans (cap_cost h.positive h.ypos)

theorem Threshold.left_ft (h : Threshold y A ζ) (H : Fourier b A c ζ) (ξ : ℝ) :
    fair b.T (fun ω ↦ penalty y (exp (-ζ*y)) ‖ft b.M (left b.T ω) ξ‖) ≤ exp (-(200*y)) := by
  have ht : b.T ⊆ box b.M := fun _ h ↦ (first_mem h).1
  simp only [penalty,ft_left ht,E_div]
  exact attenuation (exp_pos _) (by positivity)
    (linear_moment b.T _ (enough h.ypos).1) (h.linear_cost (by positivity) (H.first ξ))

theorem Threshold.right_ft (h : Threshold y A ζ) (H : Fourier b A c ζ) (ξ : ℝ) :
    both b.T b.L (fun ω τ ↦ penalty y (exp (-ζ*y)) ‖ft b.N (draw b b.kept ω τ) ξ‖) ≤
      exp (-(200*y)) := by
  simp only [penalty,ft_draw,both_div]
  have hx : 0 ≤ power b b.kept ξ := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  exact attenuation (exp_pos _) (mul_nonneg (sq_nonneg _) hx)
    (bilinear_moment b.T b.L _ (enough h.ypos).1) (h.ft_cost hx (H.second ξ))

theorem sum_cost {J : Finset ℕ} (hj : (J.card:ℝ) ≤ X) (F : ℕ → ℝ)
    (hf : ∀ i ∈ J, F i ≤ exp (-(200*y))) :
    ∑ i ∈ J, F i ≤ X*exp (-(200*y)) :=
  (sum_le_sum hf).trans (by rw [sum_const,nsmul_eq_mul]
                            exact mul_le_mul_of_nonneg_right hj (exp_pos _).le)

theorem Threshold.check (h : Threshold y A ζ) (H : Fourier b A c ζ) (f : Frame P θ κ c b) :
    both b.T b.L (checkTest b A ζ) ≤ exp (-(100*y)) := by
  have he : ((box b.N).card:ℝ) ≤ 2*exp (2*y) := by rw [← f.N_eq];exact card_box f.np.le
  have hg := grid_card f.yp.le
  unfold checkTest checkGrid
  rw [both_add,both_add,E_pair,both_left,fair,E_sum,E_pair]
  exact (add_le_add (add_le_add (sum_cost he _ fun _ hn ↦ h.entries H hn)
    (sum_cost hg _ fun k _ ↦ h.left_ft H (freq y k)))
    (sum_cost hg _ fun k _ ↦ h.right_ft H (freq y k))).trans h.pay

end
end
end ConductorCutoffs.Signs
