module

public import ConductorCutoffs.SignExpectation

/-! # Expectation, orthogonality and the norm of a linear form in signs -/

namespace ConductorCutoffs.Cube
open Real Finset Filter
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {s t x z : Finset ℕ} {u v : ℕ → ℝ} {i j r : ℕ}
variable {α β : Type*}

theorem expect_bit (hi : i ∈ s) (u : ℕ → ℝ) :
    E s u (fun x ↦ bit x i) = u i := by
  rw [E_condition hi]
  refine Eq.trans ?_ (E_const (s.erase i) u (u i))
  refine congr fun x hx ↦ ?_
  have hi' : i ∉ x := fun hh ↦ notMem_erase i s (hx hh)
  simp [bit,hi',prob]
  ring

theorem orthogonal (hi : i ∈ s) (j : ℕ) :
    fair s (fun x ↦ bit x i * bit x j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp only [← sq,bit_sq,ite_true,fair,E_const]
  rw [ite_eq_right h,fair,E_condition hi]
  refine Eq.trans ?_ (E_const (s.erase i) 0 (0:ℝ))
  refine congr fun x hx ↦ ?_
  have hi' : i ∉ x := fun hh ↦ notMem_erase i s (hx hh)
  by_cases hj : j ∈ x <;> simp [bit,hi',prob,Ne.symm h,hj] <;> ring

def lin (s : Finset ℕ) (b : ℕ → ℝ) (x : Sample) := ∑ i ∈ s, b i * bit x i

def linear (s : Finset ℕ) (b : ℕ → ℂ) (x : Sample) := ∑ i ∈ s, b i * bit x i

theorem quad (s : Finset ℕ) (u v : ℕ → ℝ) :
    fair s (fun x ↦ lin s u x * lin s v x) = ∑ i ∈ s, u i * v i := by
  simp only [lin,sum_mul,Finset.mul_sum,mul_mul_mul_comm (u _) _ (v _),fair,E_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  have hh (j : ℕ) : E s 0 (fun x ↦ u i * v j * (bit x i * bit x j)) =
      u i * v j * (if i = j then 1 else 0) := by
    rw [E_mul]
    exact congrArg _ (orthogonal hi j)
  simp [hh,hi]

theorem lin_sq (s : Finset ℕ) (u : ℕ → ℝ) :
    fair s (fun x ↦ lin s u x ^ 2) = ∑ i ∈ s, u i ^ 2 := by
  simp only [sq,quad]

theorem lin_cast (s : Finset ℕ) (u : ℕ → ℝ) (x : Sample) :
    linear s (fun i ↦ u i) x = lin s u x := by simp [linear,lin]

theorem complex_sq (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]

theorem linear_re (s : Finset ℕ) (u : ℕ → ℂ) (x : Sample) :
    (linear s u x).re = lin s (fun i ↦ (u i).re) x := by simp [linear,lin]

theorem linear_im (s : Finset ℕ) (u : ℕ → ℂ) (x : Sample) :
    (linear s u x).im = lin s (fun i ↦ (u i).im) x := by simp [linear,lin]

theorem linear_sq (s : Finset ℕ) (b : ℕ → ℂ) :
    fair s (fun x ↦ ‖linear s b x‖ ^ 2) = ∑ i ∈ s, ‖b i‖ ^ 2 := by
  simp only [complex_sq,linear_re,linear_im,E_add,lin_sq,sum_add_distrib]

end
end
end ConductorCutoffs.Cube
