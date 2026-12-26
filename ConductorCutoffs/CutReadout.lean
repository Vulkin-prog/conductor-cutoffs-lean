module

public import ConductorCutoffs.CutTest

/-! # Counting the prime factors in each class in a logarithmic window -/

namespace ConductorCutoffs.Concentration
open Real Finset Filter Primes Profiles
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι α : Type*} {l : Filter α} {Y X W F G : α → ℝ} {ν : Profile ι}
    {K : Set (Profile ι)} {m : α → Set (Profile ι) → ℝ}
    {r t y c U V p a : ℝ} {b : ι → ℝ}
open MeasureTheory
open scoped ENNReal
variable {B D : ℝ} {μ : Measure Ray} {f : Ray → ℝ} {n : ℕ} {x : Ray}
variable {P : Classes ι} {j : ι} {d p₀ : ℕ}

def count (P : Classes ι) (j : ι) (B y : ℝ) (d : ℕ) :=
  (∑ p ∈ (Primes.factors P y d j).filter (fun p : ℕ ↦ (p:ℝ) ≤ y^B), (d.factorization p:ℝ)) / S y^2

def logged (P : Classes ι) (j : ι) (B y : ℝ) (d : ℕ) :=
  (∑ p ∈ (Primes.factors P y d j).filter (fun p : ℕ ↦ (p:ℝ) ≤ y^B), (d.factorization p:ℝ)*log (p:ℝ)) / y

theorem mem_factors : p₀ ∈ Primes.factors P y d j ↔ p₀ ∈ d.primeFactors ∧ y < p₀ ∧ p₀ ∈ P.primes j := by
  simp [Primes.factors,Euler.large,and_assoc]

theorem cut_emp (P : Classes ι) (hy : 1 < y) (B : ℝ) (f : Ray → ℝ) (j : ι) (d : ℕ) :
    statistic B f j (emp P y d) =
      (∑ p ∈ (Primes.factors P y d j).filter (fun p : ℕ ↦ (p:ℝ) ≤ y^B),
        (d.factorization p:ℝ)*f (ray (point y p))) / S y^2 := by
  rw [statistic,emp_integral,Finset.sum_filter]
  refine congrArg (· / S y^2) (sum_congr rfl fun p hp ↦ ?_)
  have h := (mem_factors.mp hp).2.1
  have ht := zero_lt_one.trans hy
  have hh : u (ray (point y p)) ≤ B ↔ (p:ℝ) ≤ y^B := by
    rw [u,ray,Subtype.coe_mk,max_eq_right (point_ge hy h.le),point,div_le_iff₀ (log_pos hy),
      ← log_rpow ht,log_le_log_iff (ht.trans h) (rpow_pos_of_pos ht _)]
  rw [partialSum,if_congr hh rfl rfl,mul_ite,mul_zero]

theorem count_emp (P : Classes ι) (hy : 1 < y) (B : ℝ) (j : ι) (d : ℕ) :
    statistic B (fun _ ↦ 1) j (emp P y d) = count P j B y d := by
  rw [cut_emp P hy]
  simp [count]

theorem logged_emp (P : Classes ι) (hy : 1 < y) (B : ℝ) (j : ι) (d : ℕ) :
    statistic B u j (emp P y d) = logged P j B y d := by
  rw [cut_emp P hy,logged,S_sq hy,Finset.sum_div,Finset.sum_div]
  refine sum_congr rfl fun p hp ↦ ?_
  have h := point_ge hy (mem_factors.mp (mem_filter.mp hp).1).2.1.le
  rw [u,ray,Subtype.coe_mk,max_eq_right h,point]
  have h' := log_pos hy
  field_simp

end
end
end ConductorCutoffs.Concentration
