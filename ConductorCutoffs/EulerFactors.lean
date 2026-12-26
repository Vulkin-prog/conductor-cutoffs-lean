module

public import ConductorCutoffs.EulerAux

/-! # Bounds for the prime factors of a single integer -/

namespace ConductorCutoffs.Euler
open Finset Filter Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Primes

def large (n : ℕ) (y : ℝ) := n.primeFactors.filter (fun p : ℕ ↦ y < p)
def small (n : ℕ) (y : ℝ) := n.primeFactors.filter (fun p : ℕ ↦ (p:ℝ) ≤ y)

variable {n : ℕ} {y A : ℝ}

theorem split_sum (n : ℕ) (y : ℝ) (f : ℕ → ℝ) :
    ∑ p ∈ n.primeFactors, f p = (∑ p ∈ small n y, f p) + ∑ p ∈ large n y, f p := by
  simp only [small,large,← not_le]
  exact (sum_filter_add_sum_filter_not ..).symm

theorem small_subset (n : ℕ) (y : ℝ) : small n y ⊆ Nat.primesLE ⌊y⌋₊ := by
  intro p hp
  obtain ⟨hl,hu⟩ := mem_filter.mp hp
  exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hu,Nat.prime_of_mem_primeFactors hl⟩

theorem small_sum (n : ℕ) (y : ℝ) :
    ∑ p ∈ small n y, 1/√(p:ℝ) ≤ rootMass y :=
  sum_le_sum_of_subset_of_nonneg (small_subset ..) (fun _ _ _ ↦ by positivity)

theorem log_factorization (hn : 0 < n) :
    ∑ p ∈ n.primeFactors, (n.factorization p:ℝ)*log (p:ℝ) = log (n:ℝ) := by
  have he : (∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p) = (n:ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hf (p) (hp : p ∈ n.primeFactors) : (p:ℝ)^n.factorization p ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  rw [← he,Real.log_prod hf]
  simp only [log_pow]

theorem log_large (hn : 0 < n) (y : ℝ) :
    ∑ p ∈ large n y, (n.factorization p:ℝ)*log (p:ℝ) ≤ log (n:ℝ) := by
  rw [← log_factorization hn]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun p hp _ ↦
    mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos))

theorem card_large (hn : 0 < n) (hy : 1 < y) : (large n y).card*log y ≤ log (n:ℝ) := by
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum fun p hp ↦ ?_) (log_large hn y)
  obtain ⟨hp',hpy⟩ := mem_filter.mp hp
  have hu : 0 < n.factorization p := Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  have h := log_le_log (zero_lt_one.trans hy) hpy.le
  exact h.trans (le_mul_of_one_le_left ((log_pos hy).le.trans h) (by exact_mod_cast hu))

theorem sum_Z (hn : 0 < n) (hy : 3 ≤ y) (hu : log (n:ℝ) ≤ A*y)
    (hr : rootMass y ≤ 28*√y/log y) :
    ∑ p ∈ n.primeFactors, Z p / √(p:ℝ) ≤ (56+2*A)*S y/L y := by
  have h1 : 1 < y := by linarith
  have h2 := zero_lt_one.trans h1
  have hl := L_pos h1
  have hx := log_pos h1
  rw [split_sum n y]
  have hs : ∑ p ∈ small n y, Z p / √(p:ℝ) ≤ 2*L y*(28*√y/log y) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((small_sum n y).trans hr) (by positivity))
    rw [Finset.mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨ht,hp'⟩ := mem_filter.mp hp
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (Z_small hy (Nat.prime_of_mem_primeFactors ht) hp') (by positivity)
  have ht : ∑ p ∈ large n y, Z p / √(p:ℝ) ≤ A*y/log y * (2*L y/√y) := by
    have hc := (le_div_iff₀ hx).mpr ((card_large hn h1).trans hu)
    refine le_trans (sum_le_sum fun p hp ↦ Z_large hy (Nat.prime_of_mem_primeFactors
      (mem_filter.mp hp).1) (mem_filter.mp hp).2.le) ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  refine (add_le_add hs ht).trans_eq ?_
  have h3 := small_eq h1
  calc
    _ = (56+2*A)*L y*(√y/log y) := by
      field_simp
      rw [sq_sqrt h2.le]
      ring
    _ = _ := by rw [h3]; field_simp

end
end
end ConductorCutoffs.Euler
