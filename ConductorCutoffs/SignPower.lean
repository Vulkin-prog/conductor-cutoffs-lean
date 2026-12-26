module

public import ConductorCutoffs.RandomRows

/-! # Fourier energy of the two random coefficient sequences -/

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

theorem left_power (h : Frame P θ κ c b) (ξ : ℝ) :
    ∑ m ∈ b.T, ‖wave ξ m/(b.M:ℂ)‖^2 ≤ 2/b.M := by
  simp only [norm_div,wave_norm,Complex.norm_real,Real.norm_of_nonneg h.mp.le,sum_const,
    nsmul_eq_mul,div_pow,one_pow,mul_one_div]
  rw [div_le_div_iff₀ (sq_pos_of_pos h.mp) h.mp]
  nlinarith [mul_le_mul_of_nonneg_right h.Tcard h.mp.le]

theorem ft_cauchy (hx : 0 < X) (F : ℕ → ℝ) (ξ : ℝ) :
    ‖ft X F ξ‖^2 ≤ 2 * av X (fun n ↦ F n ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (ft_bound hx.le _ ξ) 2).trans ?_
  have h := sum_mul_sq_le_sq_mul_sq (box X) (fun _ ↦ (1:ℝ)) (fun n ↦ |F n|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs] at h
  rw [av,av,div_pow,← mul_div_assoc,div_le_div_iff₀ (sq_pos_of_pos hx) hx]
  calc
    _ ≤ (2*X*(∑ n ∈ box X, F n^2))*X := by
      exact mul_le_mul_of_nonneg_right (h.trans
        (mul_le_mul_of_nonneg_right (card_box hx.le) (sum_nonneg fun _ _ ↦ sq_nonneg _))) hx.le
    _ = _ := by ring

theorem power_bound (b : System y) (R : ℕ → ℕ → ℕ → ℝ) (ξ : ℝ) :
    power b R ξ ≤ 2 * av b.N (square b R) := by
  have hn : 0 < b.N := sq_pos_of_pos (exp_pos y)
  unfold square power
  rw [av_sum,mul_sum]
  refine sum_le_sum fun l _ ↦ ?_
  rw [av_sum,mul_sum]
  exact sum_le_sum fun m _ ↦ ft_cauchy hn (R l m) _

theorem power_row (h : Frame P θ κ c b) (hε : 0 < ε)
    (hh : Real.log 2/ε ≤ log y) (ξ : ℝ) :
    power b b.row ξ ≤ 72*exp ((2*ε-(1-θ))*y) := by
  let t := exp ((ε-(1-θ)/2)*y)
  have he : exp ((2*ε-(1-θ))*y) = t^2 := by
    rw [show (2*ε-(1-θ))*y = (ε-(1-θ)/2)*y+(ε-(1-θ)/2)*y by ring,exp_add,sq]
  rw [he]
  have hw (l : ℕ) (hl : l ∈ b.L) (m : ℕ) :
      ‖coeffs b b.row ξ l m‖ ≤ 6*t/b.C := by
    refine (ft_bound h.np.le (b.row l m) ξ).trans ?_
    have ht := div_le_div_of_nonneg_right (h.mean_response hε hh hl m) h.root.le
    simpa only [System.row,abs_div,abs_of_pos h.root,av,← Finset.sum_div,
      div_right_comm _ b.C b.N] using ht
  calc
    _ ≤ ∑ _l ∈ b.L, ∑ _m ∈ b.T, (6*t/b.C)^2 :=
      sum_le_sum fun l hl ↦ sum_le_sum fun m _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hw l hl m) 2
    _ = b.count * ((b.T.card:ℝ) * (6*t/b.C)^2) := by
      simp only [System.count,sum_const,nsmul_eq_mul]
    _ ≤ b.count * (2*b.M * (6*t/b.C)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.Tcard (sq_nonneg _)) h.cp.le
    _ = _ := by rw [div_pow,h.C_sq]; have := h.mp; have := h.cp; field_simp; ring

theorem power_kept (b : System y) (ξ : ℝ) :
    power b b.kept ξ ≤ 2*power b b.row ξ + 4*av b.N (square b (rest b)) := by
  have e := power_bound b (rest b) ξ
  suffices power b b.kept ξ ≤ 2*power b b.row ξ + 2*power b (rest b) ξ by linarith
  simp only [power,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun l _ ↦ sum_le_sum fun m _ ↦ ?_
  have hx : coeffs b (rest b) ξ l m = coeffs b b.row ξ l m - coeffs b b.kept ξ l m :=
    ft_sub _ _ _ _
  have hu := norm_sub_le (coeffs b b.row ξ l m) (coeffs b (rest b) ξ l m)
  rw [show coeffs b b.row ξ l m - coeffs b (rest b) ξ l m = coeffs b b.kept ξ l m
    by rw [hx,sub_sub_cancel]] at hu
  nlinarith [sq_nonneg (‖coeffs b b.row ξ l m‖ - ‖coeffs b (rest b) ξ l m‖),
    pow_le_pow_left₀ (norm_nonneg _) hu 2]

theorem both_av (b : System y) (R : ℕ → ℕ → ℕ → ℝ) :
    both b.T b.L (fun ω τ ↦ av b.N (fun n ↦ draw b R ω τ n ^ 2)) =
      av b.N (square b R) := by
  simp only [av,both_div]
  have he (n : ℕ) := draw_sq b R n
  unfold Cube.both at he ⊢
  simp only [E_sum,he]

end
end
end ConductorCutoffs.Signs
