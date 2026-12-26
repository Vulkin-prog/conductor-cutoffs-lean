module

public import ConductorCutoffs.PrimeScales
public import ConductorCutoffs.ProfileGap

/-! # Logarithmic exponents with the empty-set convention -/

namespace ConductorCutoffs.Primes
open MeasureTheory Real Filter Finset
open scoped ENNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {α : Type*} {l : Filter α} {Y F : α → ℝ} {a b y R : ℝ} {B : EReal}

/-- We use y = log V as the independent parameter. -/
def logRate (y a : ℝ) : EReal :=
  if 0 < a then ((log a / S y : ℝ) : EReal) else ⊥

theorem logRate_le (hy : 1 < y) : logRate y a ≤ R ↔ a ≤ exp (R*S y) := by
  by_cases ha : 0 < a
  · rw [logRate,ite_eq_left ha,EReal.coe_le_coe_iff,div_le_iff₀ (S_pos hy),log_le_iff_le_exp ha]
  · rw [logRate,ite_eq_right ha]
    exact iff_of_true bot_le ((le_of_not_gt ha).trans (exp_pos _).le)

theorem le_logRate (hy : 1 < y) : (R:EReal) ≤ logRate y a ↔ exp (R*S y) ≤ a := by
  by_cases ha : 0 < a
  · rw [logRate,ite_eq_left ha,EReal.coe_le_coe_iff,le_div_iff₀ (S_pos hy),le_log_iff_exp_le ha]
  · rw [logRate,ite_eq_right ha]
    exact iff_of_false (not_le_of_gt (EReal.bot_lt_coe _))
      (not_le_of_gt ((le_of_not_gt ha).trans_lt (exp_pos _)))

theorem rate_mono (hy : 1 < y) (h : a ≤ b) : logRate y a ≤ logRate y b := by
  unfold logRate
  by_cases ha : 0 < a
  · rw [ite_eq_left ha,ite_eq_left (ha.trans_le h),EReal.coe_le_coe_iff]
    exact div_le_div_of_nonneg_right (log_le_log ha h) (S_pos hy).le
  · rw [ite_eq_right ha]
    exact bot_le

theorem rate_upper (hy : Tendsto Y l atTop)
    (hu : ∀ R : ℝ, B < R → ∀ᶠ i in l, F i ≤ exp (R*S (Y i))) :
    limsup (fun i ↦ logRate (Y i) (F i)) l ≤ B := by
  by_contra! h
  obtain ⟨R,hR,hr⟩ := EReal.exists_between_coe_real h
  apply hr.not_ge
  refine limsup_le_of_le (h := ?_)
  filter_upwards [hu R hR,hy.eventually (eventually_gt_atTop 1)] with i hi hi'
  exact (logRate_le hi').mpr hi

theorem rate_lower (hy : Tendsto Y l atTop)
    (hu : ∀ R : ℝ, (R:EReal) < B → ∀ᶠ i in l, exp (R*S (Y i)) ≤ F i) :
    B ≤ liminf (fun i ↦ logRate (Y i) (F i)) l := by
  by_contra! h
  obtain ⟨R,hR,hr⟩ := EReal.exists_between_coe_real h
  apply hR.not_ge
  refine le_liminf_of_le (h := ?_)
  filter_upwards [hu R hr,hy.eventually (eventually_gt_atTop 1)] with i hi hi'
  exact (le_logRate hi').mpr hi

theorem absorb (C : ℝ) (h : a < b) :
    ∀ᶠ y : ℝ in atTop, C * exp (a*S y) ≤ exp (b*S y) := by
  have hh := tendsto_exp_atTop.comp (S_top.const_mul_atTop (sub_pos.mpr h))
  filter_upwards [hh.eventually (eventually_ge_atTop C)] with y hy
  exact (mul_le_mul_of_nonneg_right hy (exp_pos _).le).trans_eq (by
    rw [Function.comp_apply,← exp_add]
    ring_nf)

end
end
end ConductorCutoffs.Primes
