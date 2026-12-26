module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A rectangular incidence bound for §9

Use ordered pairs of columns. Keeping the diagonal exact is useful
also for the later count with nonuniform codegrees.
-/

namespace ConductorCutoffs
open Finset Real

@[expose] public section
noncomputable section

variable {ι κ : Type*} (I : Finset ι) (J : Finset κ)
  (P : ι → κ → Prop) [∀ i j, Decidable (P i j)]

/-- Row degrees of the incidence relation. -/
def degree (i : ι) : ℝ := ((J.filter (P i)).card : ℝ)

/-- The number of incidences, viewed in the reals. -/
def edges := ∑ i ∈ I, degree J P i

/-- Number of common neighbors of two columns. -/
def common (j k : κ) : ℝ :=
  ((I.filter (fun i => P i j ∧ P i k)).card : ℝ)

theorem edges_swap :
    edges I J P = @edges κ ι J I (Function.swap P) (fun j i => inferInstanceAs (Decidable (P i j))) := by
  simp only [edges, degree, ← sum_boole, Function.swap]
  exact sum_comm

theorem edges_card :
    edges I J P = (((I ×ˢ J).filter (fun x => P x.1 x.2)).card : ℝ) := by
  simp only [edges, degree, ← sum_boole, sum_product]

theorem count_pairs :
    ∑ i ∈ I, degree J P i ^ 2 = ∑ j ∈ J, ∑ k ∈ J, common I P j k := by
  simp only [degree, common, ← sum_boole, sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  by_cases h : P i j <;> simp [h]

theorem second_moment :
    edges I J P ^ 2 ≤ I.card * ∑ j ∈ J, ∑ k ∈ J, common I P j k := by
  rw [← count_pairs]
  simpa [edges] using sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (degree J P)

theorem pair_majorant [DecidableEq κ] (w : κ → κ → ℝ)
    (hw : ∀ j ∈ J, ∀ k ∈ J, 0 ≤ w j k)
    (h : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → common I P j k ≤ w j k) :
    ∑ j ∈ J, ∑ k ∈ J, common I P j k ≤
      edges I J P + ∑ j ∈ J, ∑ k ∈ J, w j k := by
  have hd : (∑ j ∈ J, common I P j j) = edges I J P := by
    simp only [common, and_self, edges, degree, ← sum_boole]
    exact sum_comm
  rw [← hd, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  calc
    _ ≤ ∑ k ∈ J, ((if j = k then common I P j j else 0) + w j k) := by
      refine sum_le_sum fun k hk => ?_
      split
      · subst k
        exact le_add_of_nonneg_right (hw j hj j hj)
      · rw [zero_add]
        exact h j hj k hk ‹_›
    _ = _ := by rw [sum_add_distrib]; simp [hj]

/-- An explicit form of the two-vertex Kővári–Sós–Turán inequality. -/
theorem incidence_bound {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → common I P j k ≤ D) :
    edges I J P ≤ I.card + √(D * I.card) * J.card := by
  classical
  have h₀ := second_moment I J P
  have h₁ := pair_majorant I J P (fun _ _ => D) (fun _ _ _ _ => hd) h
  have h₂ := h₀.trans (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg I.card))
  simp only [sum_const, nsmul_eq_mul] at h₂
  by_contra! hbad
  have h₃ : 0 < edges I J P - I.card - √(D * I.card) * J.card := by linarith
  have h₄ : 0 < edges I J P + √(D * I.card) * J.card :=
    add_pos_of_pos_of_nonneg (lt_of_le_of_lt (by positivity) hbad) (by positivity)
  have he : (√(D * I.card) * J.card)^2 = D * I.card * J.card^2 := by
    rw [mul_pow, sq_sqrt (by positivity)]
  have he' : (0:ℝ) ≤ I.card * (√(D * I.card) * J.card) := by positivity
  nlinarith only [mul_pos h₃ h₄, h₂, he, he']

end
end
end ConductorCutoffs
