module

public import ConductorCutoffs.SignFourth

/-! # Conditioning removes the cubic moment estimate -/

namespace ConductorCutoffs.Cube
open Real Finset Filter
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {s t x z : Finset ℕ} {u v : ℕ → ℝ} {i j r : ℕ}
variable {α β : Type*}

section Both

variable {F G : Sample → Sample → ℝ}

theorem mono (h : ∀ x ⊆ s, ∀ z ⊆ t, F x z ≤ G x z) : both s t F ≤ both s t G :=
  (legal_zero s).mono fun x hx ↦ (legal_zero t).mono (h x hx)

theorem nonneg (h : ∀ x ⊆ s, ∀ z ⊆ t, 0 ≤ F x z) : 0 ≤ both s t F :=
  (legal_zero s).nn fun x hx ↦ (legal_zero t).nn (h x hx)

theorem both_add (s t : Finset ℕ) (F G : Sample → Sample → ℝ) :
    both s t (fun x z ↦ F x z + G x z) = both s t F + both s t G := by
  simp only [both,E_add]

theorem both_mul (s t : Finset ℕ) (c : ℝ) (F : Sample → Sample → ℝ) :
    both s t (fun x z ↦ c * F x z) = c * both s t F := by
  simp only [both,E_mul]

theorem both_div (s t : Finset ℕ) (F : Sample → Sample → ℝ) (c : ℝ) :
    both s t (fun x z ↦ F x z/c) = both s t F/c := by
  simp only [both,E_div]

theorem both_const (s t : Finset ℕ) (c : ℝ) :
    both s t (fun _ _ ↦ c) = c := by simp only [both,E_const]

theorem both_left (s t : Finset ℕ) (F : Sample → ℝ) :
    both s t (fun x _ ↦ F x) = fair s F := by simp only [both,E_const]

theorem both_right (s t : Finset ℕ) (F : Sample → ℝ) :
    both s t (fun _ z ↦ F z) = fair t F := E_const ..

theorem both_swap [AddCommMonoid α] [Module ℝ α] (s t : Finset ℕ)
    (F : Sample → Sample → α) : both s t F = both t s (fun z x ↦ F x z) :=
  E_swap ..

end Both

/-- Average out the first family before applying a lower moment bound.
There is no degree restriction in that family. -/
theorem conditional {F : Sample → Sample → ℂ} {b : ℕ → ℂ}
    (h : ∀ z ⊆ t, fair s (fun x ↦ F x z) = linear t b z) :
    √(∑ j ∈ t, ‖b j‖^2) ≤ √3 * both s t (fun x z ↦ ‖F x z‖) := by
  refine (lower t b).trans (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _))
  rw [both_swap]
  exact (legal_zero t).mono fun z hz ↦ by
    rw [← h z hz]
    exact (legal_zero s).norm (fun x ↦ F x z)

theorem coefficient (hi : i ∈ s) (b : ℕ → ℂ) :
    fair s (fun x ↦ (bit x i:ℂ) * linear s b x) = b i := by
  have he (j : ℕ) :
      fair s (fun x ↦ (bit x i:ℂ) * (b j * (bit x j:ℂ))) =
        b j * (if i = j then 1 else 0) := by
    have hh (x : Sample) : (bit x i:ℂ) * (b j * (bit x j:ℂ)) =
        b j * ((bit x i * bit x j:ℝ):ℂ) := by push_cast;ring
    simp only [hh,E_mul,E_cast]
    have hu := orthogonal hi j
    unfold fair at hu
    rw [hu]
    split <;> simp
  simp only [linear,Finset.mul_sum,E_sum,he]
  simp [hi]

end
end
end ConductorCutoffs.Cube
