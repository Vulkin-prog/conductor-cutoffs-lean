module

public import ConductorCutoffs.SignLaw

/-! # Elementary identities and order estimates for finite expectations -/

namespace ConductorCutoffs.Cube
open Real Finset Filter
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {s t x z : Finset ℕ} {u v : ℕ → ℝ} {i j r : ℕ}
variable {α β : Type*}

section Module

variable [AddCommMonoid α] [Module ℝ α] {F G : Sample → α}

theorem congr (h : ∀ x ⊆ s, F x = G x) : E s u F = E s u G :=
  sum_congr rfl fun x hx ↦ congrArg _ (h x (mem_powerset.mp hx))

theorem E_const (s : Finset ℕ) (u : ℕ → ℝ) (c : α) : E s u (fun _ ↦ c) = c := by
  rw [E,← sum_smul,normalized,one_smul]

theorem E_add (s : Finset ℕ) (u : ℕ → ℝ) (F G : Sample → α) :
    E s u (fun x ↦ F x+G x) = E s u F + E s u G := by simp only [E,smul_add,sum_add_distrib]

theorem E_smul (s : Finset ℕ) (u : ℕ → ℝ) (c : ℝ) (F : Sample → α) :
    E s u (fun x ↦ c • F x) = c • E s u F := by
  rw [E,E,Finset.smul_sum]
  exact sum_congr rfl fun x _ ↦ smul_comm ..

theorem E_sum (s : Finset ℕ) (u : ℕ → ℝ) (a : Finset β) (F : β → Sample → α) :
    E s u (fun x ↦ ∑ i ∈ a, F i x) = ∑ i ∈ a, E s u (F i) := by
  simp only [E,Finset.smul_sum]
  rw [sum_comm]

theorem E_swap (s t : Finset ℕ) (u v : ℕ → ℝ) (F : Sample → Sample → α) :
    E s u (fun x ↦ E t v (F x)) = E t v (fun z ↦ E s u (fun x ↦ F x z)) := by
  simp only [E,Finset.smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ smul_comm ..

theorem E_insert (hi : i ∉ s) (u : ℕ → ℝ) (F : Sample → α) :
    E (insert i s) u F =
      E s u (fun x ↦ (1-prob u i) • F x + prob u i • F (insert i x)) := by
  rw [E,split_sum hi,E]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [weight_on hi (mem_powerset.mp hx),weight_off hi (mem_powerset.mp hx),smul_add,
    mul_comm (prob u i),mul_comm (1-prob u i),mul_smul,mul_smul]

theorem E_condition (hi : i ∈ s) (u : ℕ → ℝ) (F : Sample → α) :
    E s u F = E (s.erase i) u (fun x ↦ (1-prob u i) • F x + prob u i • F (insert i x)) := by
  simpa only [insert_erase hi] using E_insert (notMem_erase i s) u F

end Module

theorem E_mul [CommSemiring α] [Algebra ℝ α] (s : Finset ℕ) (u : ℕ → ℝ)
    (c : α) (F : Sample → α) : E s u (fun x ↦ c * F x) = c * E s u F := by
  simp only [E,Finset.mul_sum,mul_smul_comm]

theorem E_mul_right [CommSemiring α] [Algebra ℝ α] (s : Finset ℕ) (u : ℕ → ℝ)
    (F : Sample → α) (c : α) : E s u (fun x ↦ F x * c) = E s u F * c := by
  simp only [mul_comm _ c,E_mul]

theorem E_sub [AddCommGroup α] [Module ℝ α] (s : Finset ℕ) (u : ℕ → ℝ)
    (F G : Sample → α) : E s u (fun x ↦ F x - G x) = E s u F - E s u G := by
  simp only [E,smul_sub,sum_sub_distrib]

theorem E_div (s : Finset ℕ) (u : ℕ → ℝ) (F : Sample → ℝ) (c : ℝ) :
    E s u (fun x ↦ F x / c) = E s u F / c := by
  simp only [div_eq_mul_inv,E_mul_right]

theorem E_cast (s : Finset ℕ) (u : ℕ → ℝ) (F : Sample → ℝ) :
    E s u (fun x ↦ (F x : ℂ)) = ((E s u F : ℝ) : ℂ) := by simp [E,Complex.real_smul]

theorem Legal.mono (h : Legal s u) {F G : Sample → ℝ}
    (hm : ∀ x ⊆ s, F x ≤ G x) : E s u F ≤ E s u G :=
  sum_le_sum fun _ hx ↦ mul_le_mul_of_nonneg_left (hm _ (mem_powerset.mp hx)) (h.nonneg hx)

theorem Legal.nn (h : Legal s u) {F : Sample → ℝ} (hf : ∀ x ⊆ s, 0 ≤ F x) :
    0 ≤ E s u F :=
  sum_nonneg fun _ hx ↦ mul_nonneg (h.nonneg hx) (hf _ (mem_powerset.mp hx))

theorem Legal.norm [SeminormedAddCommGroup α] [NormedSpace ℝ α] (h : Legal s u)
    (F : Sample → α) : ‖E s u F‖ ≤ E s u (fun x ↦ ‖F x‖) := by
  exact (norm_sum_le ..).trans_eq (sum_congr rfl fun x hx ↦ by
    rw [norm_smul,Real.norm_of_nonneg (h.nonneg hx),smul_eq_mul])

theorem Legal.abs (h : Legal s u) (F : Sample → ℝ) :
    |E s u F| ≤ E s u (fun x ↦ |F x|) := by simpa [Real.norm_eq_abs] using h.norm F

end
end
end ConductorCutoffs.Cube
