module

public import ConductorCutoffs.AffinityScalar

/-! # Continuous positive approximation with a prescribed value at infinity -/

namespace ConductorCutoffs.Affinity
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ σ : Measure Ω}
    {a b t r : Ω → ℝ} {e z η : ℝ}

/-- Positive functions bounded above and bounded away from zero. -/
structure Between (e : ℝ) (t : Ω → ℝ) : Prop where
  meas : Measurable t
  low : ∀ x, e ≤ t x
  high : ∀ x, t x ≤ 1/e

theorem Between.norm (h : Between e t) (he : 0 < e) (x : Ω) : ‖t x‖ ≤ 1/e := by
  rw [Real.norm_of_nonneg (he.le.trans (h.low x))]
  exact h.high x

theorem Between.inv (h : Between e t) (he : 0 < e) (x : Ω) : ‖(t x)⁻¹‖ ≤ 1/e := by
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (he.le.trans (h.low x))),one_div]
  simpa only [one_div] using one_div_le_one_div_of_le he (h.low x)

theorem Between.integrable [IsFiniteMeasure σ] (h : Between e t) (he : 0 < e) :
    Integrable t σ :=
  (integrable_const (1/e)).mono' h.meas.aestronglyMeasurable (ae_of_all _ (h.norm he))

theorem Between.cost (h : Between e t) (he : 0 < e) (ha : Integrable a μ) (hb : Integrable b μ) :
    Integrable (fun x ↦ fee (a x) (b x) (t x)) μ :=
  (ha.mul_bdd h.meas.aestronglyMeasurable (ae_of_all _ (h.norm he))).add
    (hb.mul_bdd h.meas.inv.aestronglyMeasurable (ae_of_all _ (h.inv he)))

theorem Between.diff (ht : Between e t) (hr : Between e r) (he : 0 < e) (ha : Integrable a μ) :
    Integrable (fun x ↦ a x * |r x - t x|) μ := by
  refine ha.mul_bdd (c := 1/e+1/e) (continuous_abs.measurable.comp (hr.meas.sub ht.meas)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
  exact (norm_sub_le ..).trans (add_le_add (hr.norm he x) (ht.norm he x))

variable [MetricSpace Ω] [BorelSpace Ω] [ProperSpace Ω]

/-- Clip after approximating t-z in L1. -/
theorem patch [IsFiniteMeasure μ] (ht : Between e t) (he : 0 < e)
    (hz : e ≤ z) (hu : z ≤ 1/e) (hη : 0 < η) :
    ∃ r : Ω → ℝ, Continuous r ∧ HasCompactSupport (fun x ↦ r x-z) ∧ Between e r ∧
      (∫ x, |r x-t x| ∂μ) ≤ η := by
  obtain ⟨g,hg,h1,h2,_⟩ :=
    ((ht.integrable he (σ := μ)).sub (integrable_const z)).exists_hasCompactSupport_integral_sub_le hη
  let c (a : ℝ) := max e (min (1/e) (a+z))
  let r (x : Ω) := c (g x)
  have hc : Continuous r := continuous_const.max (continuous_const.min (h2.add continuous_const))
  have hk : HasCompactSupport (fun x ↦ r x - z) := by
    refine hg.comp_left (g := fun a ↦ c a - z) ?_
    simp only [c,zero_add,min_eq_right hu,max_eq_right hz,sub_self]
  have hb : Between e r := ⟨hc.measurable,fun _ ↦ le_max_left ..,
    fun _ ↦ max_le (hz.trans hu) (min_le_left ..)⟩
  refine ⟨r,hc,hk,hb,le_trans ?_ h1⟩
  refine integral_mono ((hb.integrable he).sub (ht.integrable he)).abs
    (((ht.integrable he).sub (integrable_const z)).sub
      (h2.integrable_of_hasCompactSupport hg)).norm (fun x ↦ ?_)
  change |r x-t x| ≤ ‖t x-z-g x‖
  have ha := ht.low x
  have hj := ht.high x
  unfold r c
  rw [Real.norm_eq_abs,abs_le]
  have h3 := le_abs_self (t x-z-g x)
  have h4 := neg_le_abs (t x-z-g x)
  constructor <;> rcases le_total (1/e) (g x+z) with h|h
    <;> rcases le_total e (min (1/e) (g x+z)) with hh|hh
    <;> first | rw [max_eq_right hh] | rw [max_eq_left hh]
  all_goals first | rw [min_eq_left h] at * | rw [min_eq_right h] at *
  all_goals linarith

end
end
end ConductorCutoffs.Affinity
