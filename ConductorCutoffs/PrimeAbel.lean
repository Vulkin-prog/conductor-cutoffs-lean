module

public import ConductorCutoffs.PrimeClasses

/-! # Abel summation for the reciprocal masses and the comparison integral -/

namespace ConductorCutoffs.Primes
open MeasureTheory Real Filter Finset
open scoped ENNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

def sumInv (P : Set ℕ) (A B : ℝ) := ∑ p ∈ between P A B, 1/(p:ℝ)

def base (x : ℝ) := 1/(x*log x)

variable {P : Set ℕ} {a b c d : ℝ}

theorem recip_deriv {x : ℝ} (hx : 0 < x) :
    deriv (fun t : ℝ ↦ 1/t) x = -(1/x^2) := by
  simpa only [one_div,Pi.inv_def,id_eq,neg_div] using ((hasDerivAt_id' x).inv hx.ne').deriv

theorem base_integral (ha : 1 < a) (hab : a ≤ b) :
    IntegrableOn base (Set.Icc a b) ∧ (∫ x in Set.Icc a b, base x) = log (log b) - log (log a) := by
  have hc : ContinuousOn base (Set.Icc a b) := by
    refine continuousOn_const.div (continuousOn_id.mul (continuousOn_id.log ?_)) ?_
    · exact fun _ hx ↦ (zero_lt_one.trans (ha.trans_le hx.1)).ne'
    · intro x hx
      have hh := ha.trans_le hx.1
      exact (mul_pos (zero_lt_one.trans hh) (log_pos hh)).ne'
  have hi : IntegrableOn base (Set.Icc a b) volume := hc.integrableOn_Icc
  refine ⟨hi,?_⟩
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ log (log x)) ?_
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi)
  intro x hx
  rw [Set.uIcc_of_le hab] at hx
  have hu := ha.trans_le hx.1
  have H := (Real.hasDerivAt_log (zero_lt_one.trans hu).ne').log (log_pos hu).ne'
  simpa only [base,mul_inv,div_eq_mul_inv,one_mul] using H

theorem basic (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun x ↦ count P x / x^2) (Set.Icc a b) ∧
    sumInv P a b = count P b / b - count P a / a + ∫ x in Set.Icc a b, count P x / x^2 := by
  let c (p : ℕ) := if p ∈ P then (1:ℝ) else 0
  let f (x : ℝ) := 1/x
  have hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t :=
    fun _ ht ↦ (differentiableAt_const (1:ℝ)).div differentiableAt_id (ha.trans_le ht.1).ne'
  have hd : Set.EqOn (deriv f) (fun x ↦ -(1/x^2)) (Set.Icc a b) :=
    fun _ ht ↦ recip_deriv (ha.trans_le ht.1)
  have hc : ContinuousOn (fun x ↦ -(1/x^2)) (Set.Icc a b) := by
    refine ContinuousOn.neg (continuousOn_const.div (continuousOn_id.pow 2) ?_)
    exact fun _ ht ↦ pow_ne_zero _ (ha.trans_le ht.1).ne'
  have hi : IntegrableOn (deriv f) (Set.Icc a b) volume :=
    hc.integrableOn_Icc.congr_fun hd.symm measurableSet_Icc
  have he (x : ℝ) (hx : x ∈ Set.Icc a b) :
      deriv f x * (∑ p ∈ Icc 0 ⌊x⌋₊, c p) = -(count P x / x^2) := by
    rw [hd hx,count_sum P,neg_mul,one_div,mul_comm,div_eq_mul_inv]
  constructor
  · have H := integrableOn_mul_sum_Icc (m := 0) c ha.le hi
    have H' : IntegrableOn (fun x ↦ -(count P x / x^2)) (Set.Icc a b) :=
      H.congr_fun he measurableSet_Icc
    simpa only [Pi.neg_def,neg_neg] using H'.neg
  · have H := sum_mul_eq_sub_sub_integral_mul c ha.le hab hf hi
    have hs : (∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f p * c p) = sumInv P a b := by
      simp only [c,mul_ite,mul_one,mul_zero,← sum_filter,sumInv,between,f]
    rw [hs,count_sum P,count_sum P,← integral_Icc_eq_integral_Ioc,
      setIntegral_congr_fun measurableSet_Icc he,integral_neg,sub_neg_eq_add] at H
    simpa only [f,div_eq_mul_inv,mul_comm,mul_one,one_mul] using H

end
end
end ConductorCutoffs.Primes
