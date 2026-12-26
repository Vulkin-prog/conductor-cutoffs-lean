module

public import ConductorCutoffs.SignRowMean

/-! # Random signs, linear Fourier sums and their coefficient arrays -/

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

def wave (ξ : ℝ) (n : ℕ) := FreeNumerator.phase (n*ξ)

theorem wave_norm (ξ : ℝ) (n : ℕ) : ‖wave ξ n‖ = 1 := FreeNumerator.phase_norm _

def ft (X : ℝ) (β : ℕ → ℝ) (ξ : ℝ) :=
  (∑ n ∈ box X, (β n : ℂ) * wave ξ n) / (X:ℂ)

def left (s : Finset ℕ) (ω : Sample) (m : ℕ) := if m ∈ s then bit ω m else 0

def draw (b : System y) (R : ℕ → ℕ → ℕ → ℝ) (ω τ : Sample) (n : ℕ) :=
  ∑ l ∈ b.L, (∑ m ∈ b.T, R l m n * bit ω m) * bit τ l

def coeffs (b : System y) (R : ℕ → ℕ → ℕ → ℝ) (ξ : ℝ) (l m : ℕ) :=
  ft b.N (R l m) ξ

def power (b : System y) (R : ℕ → ℕ → ℕ → ℝ) (ξ : ℝ) :=
  ∑ l ∈ b.L, ∑ m ∈ b.T, ‖coeffs b R ξ l m‖^2

theorem ft_bound (hX : 0 ≤ X) (β : ℕ → ℝ) (ξ : ℝ) :
    ‖ft X β ξ‖ ≤ av X (fun n ↦ |β n|) := by
  rw [ft,norm_div,Complex.norm_real,Real.norm_of_nonneg hX,av]
  exact div_le_div_of_nonneg_right ((norm_sum_le ..).trans_eq
    (sum_congr rfl fun _ _ ↦ by rw [norm_mul,wave_norm,mul_one,Complex.norm_real,
      Real.norm_eq_abs])) hX

theorem ft_sub (X : ℝ) (u v : ℕ → ℝ) (ξ : ℝ) :
    ft X (fun n ↦ u n - v n) ξ = ft X u ξ - ft X v ξ := by
  simp only [ft,Complex.ofReal_sub,sub_mul,sum_sub_distrib,sub_div]

theorem draw_cast (b : System y) (R : ℕ → ℕ → ℕ → ℝ) (ω τ : Sample) (n : ℕ) :
    (draw b R ω τ n:ℂ) = Cube.bilinear b.T b.L (fun l m ↦ R l m n) ω τ := by
  simp [draw,Cube.bilinear,linear]

theorem draw_sq (b : System y) (R : ℕ → ℕ → ℕ → ℝ) (n : ℕ) :
    both b.T b.L (fun ω τ ↦ draw b R ω τ n ^ 2) = square b R n := by
  simpa only [← draw_cast,Complex.norm_real,Real.norm_eq_abs,sq_abs,square]
    using bilinear_sq b.T b.L (fun l m ↦ (R l m n:ℂ))

theorem draw_sub (b : System y) (ω τ : Sample) (n : ℕ) :
    draw b b.row ω τ n - draw b b.kept ω τ n = draw b (rest b) ω τ n := by
  simp only [draw,rest,sub_mul,sum_sub_distrib]

theorem ft_left (hs : s ⊆ box X) (ω : Sample) (ξ : ℝ) :
    ft X (left s ω) ξ = linear s (fun m ↦ wave ξ m/(X:ℂ)) ω := by
  simp only [ft,left,apply_ite Complex.ofReal,Complex.ofReal_zero,ite_mul,zero_mul,← sum_filter]
  rw [filter_mem_eq_inter,inter_eq_right.mpr hs,Finset.sum_div,linear]
  exact sum_congr rfl fun m _ ↦ by ring

theorem ft_draw (b : System y) (R : ℕ → ℕ → ℕ → ℝ) (ω τ : Sample) (ξ : ℝ) :
    ft b.N (draw b R ω τ) ξ = Cube.bilinear b.T b.L (coeffs b R ξ) ω τ := by
  simp only [ft,draw,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,Finset.sum_div]
  rw [sum_comm,Cube.bilinear,linear]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [sum_comm,linear,sum_mul]
  refine sum_congr rfl fun m _ ↦ ?_
  simp only [coeffs,ft,Finset.sum_div,sum_mul]
  exact sum_congr rfl fun n _ ↦ by ring

theorem ft_draw_sq (b : System y) (R : ℕ → ℕ → ℕ → ℝ) (ξ : ℝ) :
    both b.T b.L (fun ω τ ↦ ‖ft b.N (draw b R ω τ) ξ‖^2) = power b R ξ := by
  simp only [ft_draw,bilinear_sq,power]

end
end
end ConductorCutoffs.Signs
