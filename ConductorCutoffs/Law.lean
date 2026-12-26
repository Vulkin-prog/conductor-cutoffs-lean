module

public import ConductorCutoffs.ConductorBlocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The law relating the two cutoffs on the units

The functions condKernel and denKernel are defined on all inputs.
The second keeps nonunit m, as required in the article. The multiplier
formula is asserted only when the product mn is a unit.
-/

namespace ConductorCutoffs
open Finset PrimeVariance
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

/-- Kernel in (cond), with the low-conductor part subtracted. -/
def condKernel (q : ℕ) (c : ℤ) (F : ℝ) (m n : ℕ) : ℂ :=
  (if (c : ZMod q) = ↑(m*n) then 1 else 0) -
    (∑ χ : DC q with (χ.conductor:ℝ) ≤ F, unitTerm c (m*n) χ) / (q.totient:ℂ)

/-- Kernel in (den), using k = 0,...,q-1. -/
def denKernel (q : ℕ) (c : ℤ) (D : ℝ) (m n : ℕ) : ℂ :=
  if n.Coprime q then
    (∑ k ∈ range q with D < (reducedDen q k : ℝ), additiveTerm q (offset q c m n) k) / (q:ℂ)
  else 0

def kernel (q : ℕ) (c : ℤ) (F D : ℝ) (m n : ℕ) :=
  condKernel q c F m n - denKernel q c D m n

def multiplier (q : ℕ) (F D : ℝ) (f : ℕ) : ℝ :=
  (if F < (f:ℝ) then 1 else 0) - PrimeLaw.above q f D

theorem multiplier_abs (q : ℕ) (F D : ℝ) (f : ℕ) : |multiplier q F D f| ≤ 1 := by
  obtain ⟨hl,hu⟩ := PrimeLaw.above_bounds q f D
  rw [abs_le,multiplier]
  split <;> constructor <;> linarith

variable {q m n : ℕ} [NeZero q] {c : ℤ}

theorem cond_high (hc : IsUnit (c : ZMod q)) (F : ℝ) (m n : ℕ) :
    condKernel q c F m n =
      (∑ χ : DC q with F < (χ.conductor:ℝ), unitTerm c (m*n) χ) / (q.totient:ℂ) := by
  have hp := Nat.totient_pos.mpr (NeZero.pos q)
  have he : (if (c : ZMod q) = ↑(m*n) then (1:ℂ) else 0) =
      (∑ χ : DC q, unitTerm c (m*n) χ) / (q.totient:ℂ) := by
    rw [unit_sum hc]
    split <;> simp [hp.ne']
  rw [condKernel,he,← sub_div]
  have hs := sum_filter_add_sum_filter_not (univ : Finset (DC q))
    (fun χ ↦ (χ.conductor:ℝ) ≤ F) (unitTerm c (m*n))
  simp only [not_le] at hs
  rw [← hs,add_sub_cancel_left]

theorem den_law (hc : IsUnit (c : ZMod q)) (hu : (m*n).Coprime q) (D : ℝ) :
    denKernel q c D m n =
      (∑ χ : DC q, (PrimeLaw.above q χ.conductor D : ℂ) * unitTerm c (m*n) χ) /
        (q.totient:ℂ) := by
  have hq := NeZero.pos q
  rw [denKernel,ite_eq_left (Nat.coprime_mul_iff_left.mp hu).2,← add_above hq,sum_div]
  refine Eq.trans (sum_congr rfl fun d hd ↦ law_exact hc hu d
    (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)) ?_
  rw [← sum_div]
  apply congrArg (· / (q.totient:ℂ))
  unfold lawBlock
  rw [sum_comm]
  exact sum_congr rfl fun χ _ ↦ by
    rw [← sum_mul,← Complex.ofReal_sum,PrimeLaw.atom_above hq χ.conductor_dvd_level]

/-- Lemma 3.1, for arbitrary real cutoffs. The probability in the
coefficient is the independent product measure in `PrimeLaw.above`. -/
theorem kernel_law (hc : IsUnit (c : ZMod q)) (hu : (m*n).Coprime q) (F D : ℝ) :
    kernel q c F D m n =
      (q.totient:ℂ)⁻¹ * ∑ χ : DC q, (multiplier q F D χ.conductor : ℂ) *
        conj (χ c) * χ ↑(m*n) := by
  rw [kernel,cond_high hc,den_law hc hu,← sub_div,div_eq_mul_inv,mul_comm _ (q.totient:ℂ)⁻¹,
    sum_filter,← sum_sub_distrib]
  apply congrArg ((q.totient:ℂ)⁻¹ * ·)
  refine sum_congr rfl fun χ _ ↦ ?_
  unfold multiplier unitTerm
  by_cases hh : F < (χ.conductor:ℝ) <;> simp only [hh,ite_true,ite_false,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.ofReal_zero] <;> ring

end
end
end ConductorCutoffs
