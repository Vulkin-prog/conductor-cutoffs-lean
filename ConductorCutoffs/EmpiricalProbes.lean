module

public import ConductorCutoffs.ProfileProbes
public import ConductorCutoffs.ResonatorSelection

/-! # Additive weak tests and a neighborhood stable under small extra factors -/

namespace ConductorCutoffs.Cells
open Real Finset Filter MeasureTheory Primes Profiles
open scoped ENNReal NNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} {P : Classes ι} {ν ξ : Profile ι} {y B ε δ η α θ : ℝ} {m n p : ℕ}

open Resonator

def Probe.localValue (c : Probe ι) (P : Classes ι) (y : ℝ) (p : ℕ) :=
  if p ∈ P.primes c.j then c.f (ray (point y p)) else 0

def Probe.action (c : Probe ι) (P : Classes ι) (y : ℝ) (n : ℕ) :=
  n.factorization.sum (fun p e ↦ (e:ℝ) * if y < p then c.localValue P y p else 0)

theorem Probe.local_bound (c : Probe ι) (P : Classes ι) (y : ℝ) (p : ℕ) :
    |c.localValue P y p| ≤ 1 := by
  unfold localValue
  split
  · exact c.bound _
  simp

theorem Probe.emp_eval (c : Probe ι) (P : Classes ι) (y : ℝ) (n : ℕ) :
    c.eval (emp P y n) = c.action P y n / S y^2 := by
  rw [eval,emp_integral]
  unfold action
  simp only [Finsupp.sum,Nat.support_factorization,Primes.factors,Euler.large,filter_filter,sum_filter]
  congr 1
  refine sum_congr rfl fun p _ ↦ ?_
  unfold localValue
  by_cases h : y < p <;> simp [h]

theorem Probe.eval_mul (c : Probe ι) (P : Classes ι) (y : ℝ) (hm : 0 < m) (hn : 0 < n) :
    c.eval (emp P y (m*n)) = c.eval (emp P y m) + c.eval (emp P y n) := by
  rw [emp_eval,emp_eval,emp_eval,← add_div]
  unfold action
  rw [Nat.factorization_mul hm.ne' hn.ne']
  congr 1
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [Nat.cast_add,add_mul])

theorem Probe.window_eval (c : Probe ι) {s : Finset ℕ} {R : ℕ → ℝ} {C : ℝ}
    (h : Window P y B C s R) (hn : n ∈ support s) :
    c.eval (emp P y n) = test (c.localValue P y) n / S y^2 := by
  rw [emp_eval,action,Finsupp.sum,Nat.support_factorization,test]
  congr 1
  refine sum_congr rfl fun p hp ↦ ?_
  rw [ite_eq_left (h.low p (h.sub hn hp)),Nat.factorization_eq_one_of_squarefree
    (h.sq hn) (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp),
    Nat.cast_one,one_mul]

variable [Fintype ι]

/-- Every admissible extension in the large moment budget with tiny extra
mass lies in the prescribed open set. -/
def Stable (P : Classes ι) (y η : ℝ) (O : Set (Profile ι)) (d : ℕ) :=
  ∀ k : ℕ, 0 < k → P.admissible k → InBudget (emp P y (d*k)) 4 →
    mass (emp P y k) ≤ η → emp P y (d*k) ∈ O

theorem stable_tests (P : Classes ι) {O : Set (Profile ι)} (ho : IsOpen O) (hν : ν ∈ O) :
    ∃ (T : Finset (Probe ι)) (ε : ℝ), 0 < ε ∧
      ∀ (y : ℝ) (n : ℕ), 0 < n → (∀ c ∈ T, |c.eval (emp P y n)-c.eval ν| ≤ ε) →
        Stable P y ε O n := by
  obtain ⟨T,ε,he,h⟩ := neighborhood ho hν 4
  refine ⟨T,ε/2,by positivity,fun y n hn ht k hk _ hb hm ↦ h _ hb fun c hc ↦ ?_⟩
  rw [c.eval_mul P y hn hk,add_sub_right_comm]
  exact (abs_add_le ..).trans ((add_le_add (ht _ hc) ((c.le_mass _).trans hm)).trans_eq
    (add_halves _))

theorem Stable.mono {O : Set (Profile ι)} (h : Stable P y ε O n) (he : η ≤ ε) :
    Stable P y η O n :=
  fun k hk ha hb hm ↦ h k hk ha hb (hm.trans he)

end
end
end ConductorCutoffs.Cells
