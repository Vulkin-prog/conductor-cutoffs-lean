module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-! # The finite product law of Lemma 3.1

Each prime dividing q and not f is included independently with
probability 1/p. This is a finite probability space on subsets.
-/

namespace ConductorCutoffs.PrimeLaw
open Finset

@[expose] public section
noncomputable section

def extra (q f : ℕ) := q.primeFactors \ f.primeFactors

def mass (E S : Finset ℕ) :=
  (∏ p ∈ S, (p:ℝ)⁻¹) * ∏ p ∈ E \ S, (1 - (p:ℝ)⁻¹)

def value (f : ℕ) (S : Finset ℕ) := f * ∏ p ∈ S, p

def above (q f : ℕ) (D : ℝ) :=
  ∑ S ∈ (extra q f).powerset with D < (value f S : ℝ), mass (extra q f) S

def cumulative (q f e : ℕ) :=
  ∑ S ∈ (extra q f).powerset with value f S ∣ e, mass (extra q f) S

theorem mass_nonneg (q f : ℕ) (S : Finset ℕ) : 0 ≤ mass (extra q f) S := by
  refine mul_nonneg (prod_nonneg fun _ _ ↦ by positivity) (prod_nonneg fun p hp ↦ ?_)
  have he := Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_sdiff.mp hp).1).1
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr he.pos))

/-- The probability that every selected prime satisfies P. -/
theorem all_selected (E : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ S ∈ E.powerset with (∀ p ∈ S, P p), mass E S =
      ∏ p ∈ E with ¬P p, (1 - (p:ℝ)⁻¹) := by
  let a (p : ℕ) := if P p then (p:ℝ)⁻¹ else 0
  let b (p : ℕ) := 1 - (p:ℝ)⁻¹
  have he : ∏ p ∈ E, (a p + b p) = ∏ p ∈ E with ¬P p, (1 - (p:ℝ)⁻¹) := by
    rw [prod_filter]
    refine prod_congr rfl fun p _ ↦ ?_
    by_cases h : P p <;> simp [h,a,b]
  rw [← he,prod_add,sum_filter]
  refine sum_congr rfl fun S _ ↦ ?_
  by_cases hs : ∀ p ∈ S, P p
  · rw [ite_eq_left hs,mass]
    exact congrArg (· * ∏ p ∈ E \ S, b p) (prod_congr rfl fun p hp ↦ (ite_eq_left (hs p hp)).symm)
  · rw [ite_eq_right hs]
    push Not at hs
    obtain ⟨p,hp,hn⟩ := hs
    rw [prod_eq_zero hp (show a p = 0 from ite_eq_right hn),zero_mul]

theorem normalized (E : Finset ℕ) : ∑ S ∈ E.powerset, mass E S = 1 := by
  simpa using all_selected E (fun _ ↦ True)

theorem above_bounds (q f : ℕ) (D : ℝ) : 0 ≤ above q f D ∧ above q f D ≤ 1 :=
  ⟨sum_nonneg (fun _ _ ↦ mass_nonneg _ _ _),
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ ↦ mass_nonneg _ _ _)).trans_eq (normalized _)⟩

variable {q f e : ℕ} {S : Finset ℕ}

theorem value_dvd_iff (hf : 0 < f) (he : 0 < e) (hs : S ⊆ extra q f) :
    value f S ∣ e ↔ f ∣ e ∧ ∀ p ∈ S, p ∣ e := by
  constructor
  · intro h
    exact ⟨(dvd_mul_right f _).trans h, fun p hp ↦
      (dvd_mul_of_dvd_right (dvd_prod_of_mem id hp) f).trans h⟩
  · rintro ⟨h,hh⟩
    rw [value, ← Nat.dvd_div_iff_mul_dvd h]
    have hx : 0 < e/f := Nat.div_pos (Nat.le_of_dvd he h) hf
    have hu : S ⊆ (e/f).primeFactors := by
      intro p hp
      obtain ⟨hq,hn⟩ := mem_sdiff.mp (hs hp)
      have hpr := Nat.prime_of_mem_primeFactors hq
      have hnd : ¬ p ∣ f := fun hd ↦ hn ((Nat.mem_primeFactors_of_ne_zero hf.ne').mpr ⟨hpr,hd⟩)
      have hmul : p ∣ f * (e/f) := by rw [Nat.mul_div_cancel' h]; exact hh p hp
      exact (Nat.mem_primeFactors_of_ne_zero hx.ne').mpr ⟨hpr,(hpr.dvd_mul.mp hmul).resolve_left hnd⟩
    exact (prod_dvd_prod_of_subset _ _ _ hu).trans (Nat.prod_primeFactors_dvd _)

theorem value_dvd (hq : 0 < q) (hf : f ∣ q) (hs : S ⊆ extra q f) : value f S ∣ q :=
  (value_dvd_iff (Nat.pos_of_dvd_of_pos hf hq) hq hs).mpr
    ⟨hf,fun _ hp ↦ Nat.dvd_of_mem_primeFactors (mem_sdiff.mp (hs hp)).1⟩

theorem cumulative_eq (hf : 0 < f) (he : 0 < e) :
    cumulative q f e =
      if f ∣ e then ∏ p ∈ q.primeFactors \ e.primeFactors, (1 - (p:ℝ)⁻¹) else 0 := by
  rw [cumulative,sum_filter]
  split_ifs with h
  · have hh : (extra q f).filter (fun p ↦ ¬p ∣ e) = q.primeFactors \ e.primeFactors := by
      ext p
      simp only [mem_filter,extra,mem_sdiff]
      constructor
      · rintro ⟨⟨hp,_⟩,hne⟩
        exact ⟨hp,fun hc ↦ hne (Nat.dvd_of_mem_primeFactors hc)⟩
      · rintro ⟨hp,hne⟩
        exact ⟨⟨hp,fun hc ↦ hne (Nat.primeFactors_mono h he.ne' hc)⟩,fun hd ↦
          hne ((Nat.mem_primeFactors_of_ne_zero he.ne').mpr ⟨Nat.prime_of_mem_primeFactors hp,hd⟩)⟩
    rw [← hh,← all_selected (extra q f) (fun p ↦ p ∣ e),sum_filter]
    exact sum_congr rfl fun S hs ↦ by simp only [value_dvd_iff hf he (mem_powerset.mp hs),h,true_and]
  · exact sum_eq_zero fun S _ ↦ ite_eq_right fun hv ↦ h ((dvd_mul_right _ _).trans hv)

end
end
end ConductorCutoffs.PrimeLaw
