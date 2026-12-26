module

public import ConductorCutoffs.PrimeIntegral
public import ConductorCutoffs.ProfileMaximum
public import ConductorCutoffs.EulerFactors

/-! # The measures attached to the prime factors of an integer -/

namespace ConductorCutoffs.Primes
open MeasureTheory Real Filter Finset
open scoped ENNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Profiles Euler
variable {ι : Type*} (P : Classes ι) {p n : ℕ} {y : ℝ}

def Classes.admissible (n : ℕ) := ∀ p ∈ n.primeFactors, ∃ j, p ∈ P.primes j

theorem Classes.down {q d : ℕ} (hq : 0 < q) (ha : P.admissible q) (hd : d ∣ q) :
    P.admissible d :=
  fun p hp ↦ ha p (Nat.primeFactors_mono hd hq.ne' hp)

theorem Classes.prime_iff (hp : p.Prime) :
    P.admissible p ↔ ∃ j, p ∈ P.primes j := by
  simp [Classes.admissible,hp.primeFactors]

theorem Classes.one : P.admissible 1 := by simp [Classes.admissible]

theorem all_admissible (n : ℕ) : all.admissible n :=
  fun _ hp ↦ ⟨(), Nat.prime_of_mem_primeFactors hp⟩

def factors (y : ℝ) (n : ℕ) (j : ι) := (large n y).filter (· ∈ P.primes j)

def atom (y : ℝ) (n p : ℕ) : Measure Ray :=
  ENNReal.ofReal ((n.factorization p : ℝ)/S y^2) • Measure.dirac (ray (point y p))

instance (y : ℝ) (n p : ℕ) : IsFiniteMeasure (atom y n p) := by
  constructor
  simp [atom]

/-- The measure formula of §2, with each multiplicity retained. -/
def emp (y : ℝ) (n : ℕ) : Profile ι := fun j ↦
  ⟨∑ p ∈ factors P y n j, atom y n p, by infer_instance⟩

theorem atom_integrable (y : ℝ) (n p : ℕ) (g : Ray → ℝ) :
    Integrable g (atom y n p) :=
  (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem emp_integrable (y : ℝ) (n : ℕ) (j : ι) (g : Ray → ℝ) :
    Integrable g (emp P y n j : Measure Ray) :=
  (integrable_finsetSum_measure (s := factors P y n j)).mpr (fun p _ ↦ atom_integrable y n p g)

theorem emp_integral (y : ℝ) (n : ℕ) (j : ι) (g : Ray → ℝ) :
    (∫ x, g x ∂(emp P y n j : Measure Ray)) =
      (∑ p ∈ factors P y n j, (n.factorization p : ℝ) * g (ray (point y p))) / S y^2 := by
  change (∫ x, g x ∂∑ p ∈ factors P y n j, atom y n p) = _
  rw [integral_finsetSum_measure (fun p _ ↦ atom_integrable y n p g),Finset.sum_div]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [atom,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  ring

variable [Fintype ι]

def readout (g : ι → Ray → ℝ) (y : ℝ) (p : ℕ) :=
  ∑ j, if p ∈ P.primes j then g j (ray (point y p)) else 0

theorem readout_of_mem {j : ι} (hp : p ∈ P.primes j) (g : ι → Ray → ℝ) (y : ℝ) :
    readout P g y p = g j (ray (point y p)) := by
  unfold readout
  rw [sum_eq_single j,ite_eq_left hp]
  · intro i _ h
    exact ite_eq_right (fun hi ↦ Set.disjoint_left.mp (P.disjoint h) hi hp)
  · simp

theorem readout_of_none (hp : ¬∃ j, p ∈ P.primes j) (g : ι → Ray → ℝ) (y : ℝ) :
    readout P g y p = 0 :=
  sum_eq_zero fun j _ ↦ ite_eq_right (fun h ↦ hp ⟨j,h⟩)

theorem test_emp (y : ℝ) (n : ℕ) (g : ι → Ray → ℝ) :
    (∑ j, ∫ x, g j x ∂(emp P y n j : Measure Ray)) =
      (∑ p ∈ large n y, (n.factorization p:ℝ) * readout P g y p) / S y^2 := by
  simp_rw [emp_integral,factors,sum_filter]
  rw [← Finset.sum_div,Finset.sum_comm]
  simp [readout,Finset.mul_sum,mul_ite]

theorem uniform_test (ha : P.admissible n) (y : ℝ) (g : Ray → ℝ) :
    (∑ j, ∫ x, g x ∂(emp P y n j : Measure Ray)) =
      (∑ p ∈ large n y, (n.factorization p:ℝ) * g (ray (point y p))) / S y^2 := by
  rw [test_emp P y n (fun _ ↦ g)]
  congr 1
  refine sum_congr rfl fun p hp ↦ ?_
  obtain ⟨j,hj⟩ := ha p (mem_filter.mp hp).1
  rw [readout_of_mem P hj]

theorem mass_emp (ha : P.admissible n) (y : ℝ) :
    mass (emp P y n) = (∑ p ∈ large n y, (n.factorization p:ℝ)) / S y^2 := by
  simpa [mass] using uniform_test P ha y (fun _ ↦ 1)

theorem first_emp (ha : P.admissible n) (hy : 1 < y) :
    first (emp P y n) =
      (∑ p ∈ large n y, (n.factorization p:ℝ)*log (p:ℝ)) / y := by
  unfold first moment
  rw [uniform_test P ha y u,S_sq hy,Finset.sum_div,Finset.sum_div]
  refine sum_congr rfl fun p hp ↦ ?_
  have h := point_ge hy (mem_filter.mp hp).2.le
  rw [u,ray,Subtype.coe_mk,max_eq_right h,point]
  have h' := log_pos hy
  field_simp

theorem budget_emp (hn : 0 < n) (ha : P.admissible n) (hy : 1 < y) {M : ℝ}
    (hu : (n:ℝ) ≤ exp (M*y)) : InBudget (emp P y n) M := by
  refine ⟨fun j ↦ emp_integrable P y n j u, ?_⟩
  rw [first_emp P ha hy,div_le_iff₀ (zero_lt_one.trans hy)]
  exact (log_large hn y).trans ((log_le_iff_le_exp (by positivity)).mpr hu)

theorem unit_budget (hn : 0 < n) (ha : P.admissible n) (hy : 1 < y)
    (hu : (n:ℝ) ≤ exp y) : InBudget (emp P y n) :=
  budget_emp P hn ha hy (by simpa using hu)

theorem wide_budget (hn : 0 < n) (ha : P.admissible n) (hy : 1 < y)
    (hu : (n:ℝ) ≤ 2*(exp y)^3) : InBudget (emp P y n) 4 := by
  refine budget_emp P hn ha hy (hu.trans ?_)
  rw [show 4*y=y+↑(3:ℕ)*y by push_cast; ring,exp_add,exp_natCast_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp y]) (by positivity)

end
end
end ConductorCutoffs.Primes
