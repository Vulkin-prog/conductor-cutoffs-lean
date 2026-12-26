module

public import ConductorCutoffs.ResonatorBand

/-! # Pointwise bounds for the resonator coefficients -/

namespace ConductorCutoffs.Resonator
open Real Finset Filter Primes
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {s a b : Finset ℕ} {m n p : ℕ} {R : ℕ → ℝ} {y z : ℝ}
variable {η B C σ θ t A D ε : ℝ}
variable {ι : Type*} {P : Classes ι}

structure Window (P : Classes ι) (y B C : ℝ) (s : Finset ℕ) (R : ℕ → ℝ)
    : Prop extends Weights s R where
  low : ∀ p ∈ s, y < p
  high : ∀ p ∈ s, (p:ℝ) ≤ y^B
  allowed : ∀ p ∈ s, ∃ j, p ∈ P.primes j
  cap : ∀ p ∈ s, R p * √(p:ℝ) ≤ C*S y

theorem Window.sq (h : Window P y B C s R) (hn : n ∈ support s) :
    Squarefree n := (h.primes.mem.mp hn).1

theorem Window.sub (h : Window P y B C s R) (hn : n ∈ support s) :
    n.primeFactors ⊆ s := (h.primes.mem.mp hn).2

theorem Window.pos (h : Window P y B C s R) (hn : n ∈ support s) : 0 < n :=
  Nat.pos_of_ne_zero (h.sq hn).ne_zero

theorem Window.admissible (h : Window P y B C s R) (hn : n ∈ support s) :
    P.admissible n :=
  fun p hp ↦ h.allowed p (h.sub hn hp)

theorem Window.large (h : Window P y B C s R) (hn : n ∈ support s) :
    Euler.large n y = n.primeFactors :=
  filter_true_of_mem (fun p hp ↦ h.low p (h.sub hn hp))

theorem Window.mass [Fintype ι] (h : Window P y B C s R) (hn : n ∈ support s) :
    Profiles.mass (emp P y n) = (omega n:ℝ)/S y^2 := by
  rw [mass_emp P (h.admissible hn) y,h.large hn]
  have hf (p) (hp : p ∈ n.primeFactors) : (n.factorization p:ℝ) = 1 := by
    rw [Nat.factorization_eq_one_of_squarefree (h.sq hn) (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp),Nat.cast_one]
  rw [sum_congr rfl hf]
  simp [omega]

theorem Window.cap_sq (h : Window P y B C s R) (hp : p ∈ s) :
    R p^2 * p ≤ C^2 * S y^2 := by
  have hh := pow_le_pow_left₀ (mul_nonneg (h.nn p hp) (sqrt_nonneg _)) (h.cap p hp) 2
  rwa [mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _)] at hh

theorem Window.small (h : Window P y B C s R) (hy : 1 < y) (hp : p ∈ s) :
    R p^2 + gain R p ≤ (2*C^2+1)/log y := by
  have hn := zero_lt_one.trans hy
  have hl := log_pos hy
  have hp' := h.low p hp
  have hh := hn.trans hp'
  have hu := h.cap_sq hp
  rw [S_sq hy] at hu
  have hv : R p^2 ≤ C^2 / log y := by
    apply le_of_mul_le_mul_right _ hn
    rw [div_mul_eq_mul_div]
    exact (mul_le_mul_of_nonneg_left hp'.le (sq_nonneg _)).trans (hu.trans_eq (by ring))
  have hg : gain R p ≤ R p^2 + 1/(p:ℝ) := by
    have H := sq_nonneg (R p - (√(p:ℝ))⁻¹)
    rw [sub_sq,inv_pow,sq_sqrt hh.le] at H
    rw [gain,div_eq_mul_inv,one_div]
    linarith
  have hu' := one_div_le_one_div_of_le hl ((log_le_sub_one_of_pos hn).trans (by linarith : y-1 ≤ p))
  rw [add_div,mul_div_assoc]
  linarith

theorem Window.max_weight (h : Window P y B C s R) (hy : 1 < y)
    (hc : C^2 ≤ log y) (hn : n ∈ support s) (hm : (omega n:ℝ) ≤ A*S y^2)
    (hd : 0 < D) (hl : D ≤ n) :
    coeff s R n ^ 2 ≤ exp (A*y) / D := by
  have hp := h.pos hn
  have hu := h.sq hn
  have hlog := log_pos hy
  have hden := denominator_ge s R
  rw [coeff,div_pow,sq_sqrt (zero_le_one.trans hden),← prod_pow]
  refine (div_le_self (by positivity) hden).trans ?_
  rw [le_div_iff₀ hd]
  refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ ∏ p ∈ n.primeFactors, R p^2)).trans ?_
  have he : (n:ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ) := by
    rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hu]
  rw [he,← prod_mul_distrib]
  refine le_trans (prod_le_prod₀ (fun _ _ ↦ by positivity)
    (g := fun _ ↦ y) (fun p h₀ ↦ ?_)) ?_
  · refine (h.cap_sq (h.sub hn h₀)).trans ?_
    rw [S_sq hy]
    exact (mul_le_mul_of_nonneg_right hc (by have := zero_lt_one.trans hy; positivity)).trans_eq
      (by field_simp)
  · rw [prod_const,← log_le_iff_le_exp (by have := zero_lt_one.trans hy; positivity),log_pow]
    rw [S_sq hy] at hm
    exact (mul_le_mul_of_nonneg_right hm hlog.le).trans_eq (by field_simp)

end
end
end ConductorCutoffs.Resonator
