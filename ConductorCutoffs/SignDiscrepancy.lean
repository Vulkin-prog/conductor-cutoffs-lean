module

public import ConductorCutoffs.SampleError
public import ConductorCutoffs.SignFourier

/-! # Conditioning the original discrepancy and extracting a single sign coefficient -/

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

def pairing (b : System y) (q : ℕ) (α β : ℕ → ℝ) :=
  ∑ n ∈ box b.N, (β n:ℂ) * ∑ m ∈ box b.M, (α m:ℂ) * kernel q b.a (exp y) (exp y) m n

def test (b : System y) (q : ℕ) (R : ℕ → ℕ → ℕ → ℝ) (ω τ : Sample) :=
  pairing b q (left b.T ω) (draw b R ω τ)

def actual (b : System y) (q l : ℕ) :=
  (∑ m ∈ b.T, sampled b q l m) / (b.C:ℂ)

def mainTerm (b : System y) (q l : ℕ) :=
  Mq b q * b.N / ((q:ℝ)*b.C) * pickup b q l

theorem test_eq (b : System y) (q : ℕ) (R : ℕ → ℕ → ℕ → ℝ) (ω τ : Sample) :
    test b q R ω τ =
      ∑ n ∈ box b.N, ∑ m ∈ b.T,
        ((bit ω m:ℂ) * draw b R ω τ n) * kernel q b.a (exp y) (exp y) m n := by
  unfold test pairing
  refine sum_congr rfl fun n _ ↦ ?_
  have ht : b.T ⊆ box b.M := fun _ h ↦ (first_mem h).1
  simp only [left,apply_ite Complex.ofReal,Complex.ofReal_zero,ite_mul,zero_mul,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr ht,mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem row_mean (hm : m ∈ b.T) (R : ℕ → ℕ → ℕ → ℝ) (τ : Sample) (n : ℕ) :
    fair b.T (fun ω ↦ (bit ω m:ℂ) * draw b R ω τ n) =
      ∑ l ∈ b.L, (R l m n:ℂ) * bit τ l := by
  have he (ω : Sample) :
      (draw b R ω τ n:ℂ) = ∑ l ∈ b.L, linear b.T (fun i ↦ R l i n) ω * bit τ l :=
    draw_cast ..
  simp only [he,mul_sum,← mul_assoc,E_sum,E_mul_right,coefficient hm]

theorem test_mean (b : System y) (q : ℕ) (τ : Sample) :
    fair b.T (fun ω ↦ test b q b.row ω τ) = linear b.L (actual b q) τ := by
  have he (n : ℕ) :
      (∑ m ∈ b.T, fair b.T (fun ω ↦ (bit ω m:ℂ) * draw b b.row ω τ n) *
        kernel q b.a (exp y) (exp y) m n) =
      ∑ l ∈ b.L, ∑ m ∈ b.T, ((b.row l m n:ℂ) * bit τ l) * kernel q b.a (exp y) (exp y) m n := by
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun m hm ↦ by rw [row_mean hm,sum_mul]
  simp only [test_eq,E_sum,E_mul_right,he]
  rw [sum_comm,linear]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [sum_comm]
  simp only [actual,sampled,responseSum,Finset.sum_div,sum_mul,System.row,Complex.ofReal_div]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem test_coefficient (hl : l ∈ b.L) (q : ℕ) :
    both b.T b.L (fun ω τ ↦ (bit τ l:ℂ) * test b q b.row ω τ) = actual b q l := by
  rw [both_swap]
  simp only [Cube.both,E_mul,test_mean,coefficient hl]

theorem test_lower (b : System y) (q : ℕ) :
    √(∑ l ∈ b.L, ‖actual b q l‖^2) ≤
      √3 * both b.T b.L (fun ω τ ↦ ‖test b q b.row ω τ‖) :=
  Cube.conditional (fun τ _ ↦ test_mean b q τ)

end
end
end ConductorCutoffs.Signs
