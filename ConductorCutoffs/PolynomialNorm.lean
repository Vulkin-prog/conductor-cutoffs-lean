module

public import ConductorCutoffs.DividedValues
public import ConductorCutoffs.DivisorMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The polynomial matrix estimates of Theorem 9.2 -/

namespace ConductorCutoffs
open Real Polynomial Finset Filter
open scoped Matrix.Norms.L2Operator

@[expose] public section
noncomputable section

theorem divisorKernel_zero {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    divisorKernel 0 m n = gcdKernel m n := by
  have hd := Nat.gcd_pos_of_pos_left n hm
  simp only [divisorKernel, rpow_zero, one_mul, top_nat hm hn, top_nat hn hm, Nat.gcd_comm n m,
    Nat.cast_div (Nat.gcd_dvd_left m n) (by positivity : (m.gcd n : ℝ) ≠ 0),
    Nat.cast_div (Nat.gcd_dvd_right m n) (by positivity : (m.gcd n : ℝ) ≠ 0)]
  rw [div_mul_div_comm, Real.sqrt_div (by positivity), ← sq, Real.sqrt_sq (by positivity),
    one_div, inv_div, gcdKernel]

namespace DividedDyad

variable {P : ℤ[X]} {Y : ℝ} {S : Finset ℕ} {d : ℕ}

def comparison (P : ℤ[X]) :=
  shapeSize (realPoly P) / ((realPoly P).leadingCoeff / 2)

theorem comparison_pos (hp : AdmissiblePoly P) : 0 < comparison P :=
  div_pos (zero_lt_one.trans_le (shapeSize_one _)) (half_pos hp.lead_real)

theorem comparable (h : DividedDyad P Y S d) (i j : S) :
    (dividedIndex P d S i : ℝ) ≤ comparison P * dividedIndex P d S j := by
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr h.pos : 0 < (d : ℝ))
  rw [mul_assoc, dividedIndex, dividedIndex, h.restore i.property, h.restore j.property]
  refine (h.upper i.property).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h.lower j.property)
    (comparison_pos h.poly).le)
  rw [comparison, ← mul_assoc, div_mul_cancel₀ _ (half_pos h.poly.lead_real).ne']

theorem uniform (h : DividedDyad P Y S d) :
    ‖gcdMatrix (dividedIndex P d S)‖ ≤ ratioConstant * √(comparison P * D P) := by
  refine h.multiplicity.dominated h.index_inj (index_mem P S d)
    (comparison_pos h.poly).le h.comparable ?_
  intro i j
  rw [gcdMatrix, Matrix.of_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (gcdKernel_nonneg _ _)]

def cap (P : ℤ[X]) (Y : ℝ) := ⌊shapeSize (realPoly P) * Y^(realPoly P).natDegree⌋₊

theorem cap_one (P : ℤ[X]) (hy : 1 ≤ Y) : 1 ≤ cap P Y :=
  Nat.floor_pos.mpr (one_le_mul_of_one_le_of_one_le (shapeSize_one _) (one_le_pow₀ hy))

theorem below (h : DividedDyad P Y S d) (i : S) : dividedIndex P d S i ≤ cap P Y := by
  have h0 := zero_le_one.trans h.far.toLargeScale.1
  apply Nat.le_floor
  rw [dividedIndex]
  refine (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Nat.one_le_cast.mpr h.pos : (1:ℝ) ≤ d)).trans ?_
  rw [h.restore i.property]
  exact (h.upper i.property).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ h0 (by linarith) _) (zero_le_one.trans (shapeSize_one _)))

def logFactor (P : ℤ[X]) :=
  1 + log (shapeSize (realPoly P)) + ((realPoly P).natDegree : ℝ)

theorem logFactor_pos (P : ℤ[X]) : 0 < logFactor P := by
  have h0 := Real.log_nonneg (shapeSize_one (realPoly P))
  unfold logFactor
  positivity

theorem log_cap (P : ℤ[X]) (hy : 1 ≤ Y) (hl : 1 ≤ log Y) :
    1 + log (cap P Y) ≤ logFactor P * log Y := by
  have hy0 := zero_lt_one.trans_le hy
  have hs := zero_lt_one.trans_le (shapeSize_one (realPoly P))
  have hn : 0 < (cap P Y : ℝ) := Nat.cast_pos.mpr (cap_one P hy)
  have he := Real.log_le_log hn (Nat.floor_le (by positivity :
    0 ≤ shapeSize (realPoly P) * Y^(realPoly P).natDegree))
  rw [Real.log_mul hs.ne' (by positivity), Real.log_pow] at he
  unfold logFactor
  have h0 := Real.log_nonneg (shapeSize_one (realPoly P))
  linarith only [he, le_mul_of_one_le_right (by positivity :
    0 ≤ 1 + log (shapeSize (realPoly P))) hl]

def weightedConstant (P : ℤ[X]) (a : ℝ) := 1 + √(D P) * logFactor P ^ logExponent a

theorem weighted (h : DividedDyad P Y S d) (hl : 1 ≤ log Y) (a : ℝ) :
    ‖divisorMatrix a (dividedIndex P d S)‖ ≤ weightedConstant P a * log Y ^ logExponent a := by
  have hy : 1 ≤ Y := by linarith [h.large]
  have hn := cap_one P hy
  refine (h.multiplicity.divisor_norm h.index_inj (index_mem P S d) hn h.below a).trans ?_
  have h0 := Real.log_nonneg (Nat.one_le_cast.mpr hn : (1:ℝ) ≤ cap P Y)
  rw [weightedConstant, add_mul, one_mul, mul_assoc, ← mul_pow]
  exact add_le_add (one_le_pow₀ hl) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (log_cap P hy hl) _) (sqrt_nonneg _))

end DividedDyad

open DividedDyad
/-- Theorem 9.2. The unweighted constant depends only on the integer polynomial.
The logarithmic exponent depends only on the real exponent of the divisor count.
The same threshold works for every subset, common divisor and weight. -/
theorem polynomial_norm {P : ℤ[X]} (hp : AdmissiblePoly P) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ → ℝ, (∀ a, 0 < C a) ∧
      ∀ᶠ Y : ℝ in atTop, ∀ S : Finset ℕ, S ⊆ dyad Y → ∀ d : ℕ, 0 < d →
        (∀ n ∈ S, (d : ℤ) ∣ intValue P n) →
          Function.Injective (dividedIndex P d S) ∧
          (∀ i, 0 < dividedIndex P d S i) ∧
          ‖gcdMatrix (dividedIndex P d S)‖ ≤ B ∧
          ∀ a : ℝ, 0 < a → ‖divisorMatrix a (dividedIndex P d S)‖ ≤ C a * log Y ^ logExponent a := by
  refine ⟨ConductorCutoffs.ratioConstant * √(comparison P * D P),
      mul_pos ratioConstant_pos (Real.sqrt_pos.mpr (mul_pos (comparison_pos hp)
        (zero_lt_one.trans_le (D_one P)))), weightedConstant P, ?_, ?_⟩
  · intro a
    have hu := DividedDyad.logFactor_pos P
    unfold DividedDyad.weightedConstant
    positivity
  filter_upwards [far_eventually hp.lead_real, eventually_ge_atTop (exp 1)]
    with Y hh hy S hs d hd hdv
  have h : DividedDyad P Y S d := ⟨hp,hh.1,hh.2,hs,hd,hdv⟩
  have hl := Real.log_le_log (exp_pos _) hy
  rw [Real.log_exp] at hl
  exact ⟨h.index_inj,fun i ↦ h.val_pos i.property,h.uniform,fun a _ ↦ h.weighted hl a⟩

end
end
end ConductorCutoffs
