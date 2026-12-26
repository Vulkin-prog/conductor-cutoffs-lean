module

public import ConductorCutoffs.SignJensen
public import ConductorCutoffs.SignComplex

/-! # Second and high moments of a bilinear form in two independent sign families -/

namespace ConductorCutoffs.Cube
open Real Finset Filter
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {s t x z : Finset ℕ} {u v : ℕ → ℝ} {i j r : ℕ}
variable {α β : Type*}

def bilinear (s t : Finset ℕ) (b : ℕ → ℕ → ℂ) (x z : Sample) :=
  linear t (fun j ↦ linear s (b j) x) z

def both [AddCommMonoid α] [Module ℝ α] (s t : Finset ℕ) (F : Sample → Sample → α) :=
  fair s (fun x ↦ fair t (F x))

theorem bilinear_sq (s t : Finset ℕ) (b : ℕ → ℕ → ℂ) :
    both s t (fun x z ↦ ‖bilinear s t b x z‖^2) = ∑ j ∈ t, ∑ i ∈ s, ‖b j i‖^2 := by
  simp only [both,bilinear,linear_sq,E_sum]

theorem bilinear_moment (s t : Finset ℕ) (b : ℕ → ℕ → ℂ) (hr : 0 < r) :
    both s t (fun x z ↦ ‖bilinear s t b x z‖^(2*r)) ≤
      ((32*r:ℝ)^2*(∑ j ∈ t, ∑ i ∈ s, ‖b j i‖^2))^r := by
  let V (j : ℕ) := ∑ i ∈ s, ‖b j i‖^2
  have hv (j) (_ : j ∈ t) : 0 ≤ V j := sum_nonneg fun _ _ ↦ sq_nonneg _
  let F (j : ℕ) (x : Sample) := ‖linear s (b j) x‖^2
  have hf (j) (_ : j ∈ t) (x : Sample) : 0 ≤ F j x := sq_nonneg _
  have hz (j) (_ : j ∈ t) (h : V j = 0) (x : Sample) : F j x = 0 := by
    have hh := (sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ s) ↦ sq_nonneg ‖b j i‖)).mp h
    have hl : linear s (b j) x = 0 := by
      refine sum_eq_zero fun i hi ↦ ?_
      have he := hh i hi
      simp only [sq_eq_zero_iff,norm_eq_zero] at he
      simp [he]
    simp [F,hl]
  have hm (j) (_ : j ∈ t) :
      E s 0 (fun x ↦ F j x ^ r) ≤ (32*r*V j)^r := by
    simpa only [F,V,pow_mul] using linear_moment s (b j) hr
  have h := (legal_zero s).sum_moment hv hf hz (by positivity) hm
  refine ((legal_zero s).mono fun x _ ↦ linear_moment t (fun j ↦ linear s (b j) x) hr).trans ?_
  simp only [mul_pow (32*r:ℝ),E_mul]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (32*r:ℝ)^r)).trans_eq ?_
  rw [← mul_pow,← mul_assoc,← sq]

theorem E_pair [AddCommMonoid α] [Module ℝ α] (s t : Finset ℕ) (a : Finset β)
    (F : β → Sample → Sample → α) :
    both s t (fun x z ↦ ∑ i ∈ a, F i x z) = ∑ i ∈ a, both s t (F i) := by
  simp only [both,E_sum]

end
end
end ConductorCutoffs.Cube
