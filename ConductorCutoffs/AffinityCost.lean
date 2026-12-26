module

public import ConductorCutoffs.PositivePatch

/-! # A quantitative affinity bound including a singular measure -/

namespace ConductorCutoffs.Affinity
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ σ : Measure Ω}
    {a b t r : Ω → ℝ} {e : ℝ}

structure Density (μ : Measure Ω) (a : Ω → ℝ) : Prop where
  meas : Measurable a
  nonneg : ∀ x, 0 ≤ a x
  finite : Integrable a μ

def value (μ : Measure Ω) (a b : Ω → ℝ) :=
  ∫ x, 2 * √(a x) * √(b x) ∂μ

def cost (μ σ : Measure Ω) (a b t : Ω → ℝ) :=
  (∫ x, fee (a x) (b x) (t x) ∂μ) + ∫ x, t x ∂σ

def total (μ σ : Measure Ω) (a b : Ω → ℝ) :=
  (∫ x, a x + b x ∂μ) + ∫ _x, (1:ℝ) ∂σ

theorem affinity_integrable (ha : Density μ a) (hb : Density μ b) :
    Integrable (fun x ↦ 2 * √(a x) * √(b x)) μ := by
  refine (ha.finite.add hb.finite).mono'
    ((measurable_const.mul ha.meas.sqrt).mul hb.meas.sqrt).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  simpa only [fee,mul_one,inv_one,Pi.add_apply] using lower (ha.nonneg x) (hb.nonneg x) one_pos

theorem cost_ge (σ : Measure Ω) (ha : Density μ a) (hb : Density μ b)
    (ht : Between e t) (he : 0 < e) : value μ a b ≤ cost μ σ a b t := by
  refine le_add_of_le_of_nonneg (integral_mono (affinity_integrable ha hb)
    (ht.cost he ha.finite hb.finite) fun x ↦ lower (ha.nonneg x) (hb.nonneg x)
      (he.trans_le (ht.low x))) ?_
  exact integral_nonneg fun x ↦ he.le.trans (ht.low x)

theorem measurable_test [IsFiniteMeasure σ] (hs : σ ⟂ₘ μ) (ha : Density μ a) (hb : Density μ b)
    (he : 0 < e) (he' : e ≤ 1) :
    ∃ t : Ω → ℝ, Between e t ∧ cost μ σ a b t ≤ value μ a b + e * total μ σ a b := by
  obtain ⟨S,hS,hσ,hμ⟩ := hs
  let f (x : Ω) := smoothRatio e (a x) (b x)
  have hf : Measurable f := by
    refine Measurable.ite (measurableSet_eq_fun (ha.meas.sqrt.add hb.meas.sqrt) measurable_const)
      measurable_const ?_
    exact (hb.meas.sqrt.add (measurable_const.mul ha.meas.sqrt)).div
      (ha.meas.sqrt.add (measurable_const.mul hb.meas.sqrt))
  let t (x : Ω) := if x ∈ S then f x else e
  have ht : Between e t := by
    refine ⟨hf.ite hS measurable_const,fun x ↦ ?_,fun x ↦ ?_⟩
    · unfold t; split
      · exact (upper (ha.nonneg x) (hb.nonneg x) he he').1
      · exact le_rfl
    · unfold t; split
      · exact (upper (ha.nonneg x) (hb.nonneg x) he he').2.1
      · exact he'.trans ((one_le_div he).mpr he')
  have hs : (∫ x, t x ∂σ) = e * ∫ _x, (1:ℝ) ∂σ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hσ] with x hx
    simp [t,hx]
  have hi : Integrable (fun x ↦ e * (a x + b x)) μ := (ha.finite.add hb.finite).const_mul e
  have hv : (∫ x, fee (a x) (b x) (t x) ∂μ) ≤
      value μ a b + e * (∫ x, a x + b x ∂μ) := by
    rw [value,← integral_const_mul,← integral_add (affinity_integrable ha hb) hi]
    refine integral_mono_ae (ht.cost he ha.finite hb.finite)
      ((affinity_integrable ha hb).add hi) ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμ] with x hx
    have hh : x ∈ S := not_not.mp hx
    rw [show t x = f x from ite_eq_left hh]
    exact (upper (ha.nonneg x) (hb.nonneg x) he he').2.2
  exact ⟨t,ht,by rw [cost,total,hs,mul_add,← add_assoc]; exact add_le_add_left hv _⟩

end
end
end ConductorCutoffs.Affinity
