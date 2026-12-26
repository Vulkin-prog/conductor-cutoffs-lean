module

public import ConductorCutoffs.LastAverage

/-! # Quadratic estimates for the raw and truncated coefficient arrays -/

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

def square (b : System y) (F : ℕ → ℕ → ℕ → ℝ) (n : ℕ) :=
  ∑ l ∈ b.L, ∑ m ∈ b.T, F l m n ^ 2

def rest (b : System y) (l m n : ℕ) := b.row l m n - b.kept l m n

theorem square_nn (b : System y) (F : ℕ → ℕ → ℕ → ℝ) (n : ℕ) : 0 ≤ square b F n :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

theorem square_kept (b : System y) (n : ℕ) :
    square b b.kept n = if b.error n ≤ 1 then square b b.row n else 0 := by
  by_cases hh : b.error n ≤ 1 <;> simp [square,System.kept,System.row,System.truncated,hh]

theorem square_rest (b : System y) (n : ℕ) :
    square b (rest b) n = if b.error n ≤ 1 then 0 else square b b.row n := by
  by_cases hh : b.error n ≤ 1 <;> simp [square,rest,System.kept,System.row,System.truncated,hh]

theorem Frame.raw (h : Frame P θ κ c b)
    (ht : exp ((1-θ)/2*y) ≤ 3/5*exp ((1-θ)*y)) (hn : n ∈ box b.N) :
    square b b.row n ≤ spike θ κ * y * (2+b.error n) := by
  have hc := h.cp
  have hp := h.mp
  have h₀ := spike_pos h.theta h.kpos
  have hy := h.yp
  simp only [square,System.row,System.response,div_pow,mul_pow,← Finset.sum_div]
  rw [h.C_sq,div_le_iff₀ (mul_pos hp hc),sum_comm]
  have hh (m : ℕ) (hm : m ∈ b.T) :
      ∑ l ∈ b.L, U b.a l (m*n)^2 * b.profile (m*n)^2 ≤
        spike θ κ * y * b.count * b.profile (m*n)^2 := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (h.large_average ht (first_mem hm).1 hn) (sq_nonneg _)
  refine (sum_le_sum hh).trans ?_
  rw [← Finset.mul_sum]
  have hs : ∑ m ∈ b.T, b.profile (m*n)^2 ≤ ∑ m ∈ box b.M, b.profile (m*n)^2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have hu : ∑ m ∈ b.T, b.profile (m*n)^2 ≤ (2+b.error n)*b.M :=
    hs.trans ((div_le_iff₀ hp).mp (h.quadratic.square n))
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ spike θ κ * y * b.count)).trans_eq
    (by ring)

theorem Frame.rows (h : Frame P θ κ c b)
    (ht : exp ((1-θ)/2*y) ≤ 3/5*exp ((1-θ)*y)) (hn : n ∈ box b.N) :
    square b b.kept n ≤ 3*spike θ κ*y ∧
    square b (rest b) n ≤ 3*spike θ κ*y*b.error n := by
  have hh := h.raw ht hn
  have hx := mul_pos (spike_pos h.theta h.kpos) h.yp
  have hu : 0 ≤ b.error n := h.quadratic.nonneg n
  rw [square_kept,square_rest]
  split
  next he =>
    constructor
    · linarith [mul_le_mul_of_nonneg_left he hx.le]
    exact mul_nonneg (by linarith) hu
  next he =>
    constructor
    · linarith
    linarith [mul_le_mul_of_nonneg_left (le_of_not_ge he) hx.le]

theorem Frame.removed (h : Frame P θ κ c b)
    (ht : exp ((1-θ)/2*y) ≤ 3/5*exp ((1-θ)*y)) :
    av b.N (square b (rest b)) ≤ 18*spike θ κ*y*exp (-c*y) := by
  have hx := spike_pos h.theta h.kpos
  have hy := h.yp
  refine (av_mono h.np.le (fun n hn ↦ (h.rows ht hn).2)).trans ?_
  rw [av_mul]
  exact (mul_le_mul_of_nonneg_left h.quadratic.loss
    (by positivity : 0 ≤ 3*spike θ κ*y)).trans_eq (by ring)

end
end
end ConductorCutoffs.Signs
