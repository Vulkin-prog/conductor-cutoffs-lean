module

public import ConductorCutoffs.SignCondition

/-! # A simultaneous selection estimate on two biased sign cubes -/

namespace ConductorCutoffs.Cube
open Real Finset Filter
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {s t x z : Finset ℕ} {u v : ℕ → ℝ} {i j r : ℕ}
variable {α β : Type*}

variable {D H U : ℝ} {F G : Sample → Sample → ℝ}

theorem Legal.exists_ge (h : Legal s u) (f : Sample → ℝ) :
    ∃ x ⊆ s, E s u f ≤ f x := by
  obtain ⟨x,hx,hf⟩ := s.powerset.exists_max_image f (by simp)
  exact ⟨x,mem_powerset.mp hx,(h.mono (G := fun _ ↦ f x) fun _ hy ↦
    hf _ (mem_powerset.mpr hy)).trans_eq (E_const ..)⟩

/-- Subtract a multiple of the cost of the constraints. The good point
must meet every constraint when the lower bound is positive. -/
theorem select (hs : Legal s u) (ht : Legal t v)
    (hu : 0 ≤ U) (hf : ∀ x z, F x z ≤ U) (hg : ∀ x z, 0 ≤ G x z)
    (hh : 0 < H) (hD : E s u (fun x ↦ E t v (G x)) ≤ D)
    (hl : H + U*D ≤ E s u (fun x ↦ E t v (F x))) :
    ∃ x z : Sample, G x z < 1 ∧ H ≤ F x z := by
  let L (x z : Sample) := F x z - U*G x z
  obtain ⟨x,_,hx⟩ := hs.exists_ge fun x ↦ E t v (L x)
  obtain ⟨z,_,hz⟩ := ht.exists_ge (L x)
  have he := hx.trans hz
  simp only [L,E_sub,E_mul] at he
  have hn : H ≤ F x z - U*G x z := by
    linarith only [he,hl,mul_le_mul_of_nonneg_left hD hu]
  refine ⟨x,z,?_,hn.trans (sub_le_self _ (mul_nonneg hu (hg _ _)))⟩
  by_contra! h
  linarith only [hh,hn,hf x z,le_mul_of_one_le_right hu h]

theorem both_sub (s t : Finset ℕ) (F G : Sample → Sample → ℝ) :
    both s t (fun x z ↦ F x z - G x z) = both s t F - both s t G := by simp only [both,E_sub]

theorem both_square (s t : Finset ℕ) (F : Sample → Sample → ℝ) :
    (both s t F)^2 ≤ both s t (fun x z ↦ F x z ^2) := by
  have hh : 0 ≤ both s t (fun x z ↦ (F x z-both s t F)^2) :=
    nonneg fun _ _ _ _ ↦ sq_nonneg _
  simp only [sub_sq,show ∀ x z, 2 * F x z * both s t F = (2 * both s t F)*F x z from
    fun _ _ ↦ by ring,both_add,both_sub,both_const,both_mul] at hh
  linarith

end
end
end ConductorCutoffs.Cube
