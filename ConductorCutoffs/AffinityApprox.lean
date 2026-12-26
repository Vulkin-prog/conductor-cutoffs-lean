module

public import ConductorCutoffs.AffinityCost

/-! # Affinity as the infimum over continuous compact perturbations -/

namespace ConductorCutoffs.Affinity
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ σ : Measure Ω}
    {a b t r : Ω → ℝ} {e z η : ℝ} [IsFiniteMeasure σ]

def control (μ σ : Measure Ω) (a b : Ω → ℝ) :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (a x + b x)) + σ

theorem finite_control (σ : Measure Ω) [IsFiniteMeasure σ]
    (ha : Density μ a) (hb : Density μ b) :
    IsFiniteMeasure (control μ σ a b) := by
  let : IsFiniteMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (a x + b x))) :=
    isFiniteMeasure_withDensity_ofReal (ha.finite.add hb.finite).hasFiniteIntegral
  unfold control
  infer_instance

theorem control_value (ha : Density μ a) (hb : Density μ b)
    (ht : Between e t) (hr : Between e r) (he : 0 < e) :
    (∫ x, |r x - t x| ∂control μ σ a b) =
      (∫ x, (a x+b x) * |r x - t x| ∂μ) + ∫ x, |r x - t x| ∂σ := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (a x+b x)) :=
    (ha.meas.add hb.meas).ennreal_ofReal
  have hs : ∀ᵐ x ∂μ, ENNReal.ofReal (a x+b x) < ∞ := ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top)
  have hc : ∀ x, (ENNReal.ofReal (a x+b x)).toReal = a x+b x :=
    fun x ↦ ENNReal.toReal_ofReal (add_nonneg (ha.nonneg x) (hb.nonneg x))
  have hi : Integrable (fun x ↦ |r x - t x|) (μ.withDensity (fun x ↦ ENNReal.ofReal (a x+b x))) := by
    rw [integrable_withDensity_iff_integrable_smul' hm hs]
    simp only [hc,smul_eq_mul]
    exact ht.diff hr he (ha.finite.add hb.finite)
  have hj : Integrable (fun x ↦ |r x - t x|) σ :=
    ((hr.integrable he).sub (ht.integrable he)).abs
  rw [control,integral_add_measure hi hj,integral_withDensity_eq_integral_toReal_smul hm hs]
  simp only [hc,smul_eq_mul]

theorem cost_stable (ha : Density μ a) (hb : Density μ b) (ht : Between e t)
    (hr : Between e r) (he : 0 < e) (he' : e ≤ 1) :
    cost μ σ a b r ≤ cost μ σ a b t + (e^2)⁻¹ * ∫ x, |r x-t x| ∂control μ σ a b := by
  have hi : Integrable (fun x ↦ (a x + b x) * |r x - t x|) μ :=
    ht.diff hr he (ha.finite.add hb.finite)
  have hj : Integrable (fun x ↦ |r x - t x|) σ :=
    ((hr.integrable he).sub (ht.integrable he)).abs
  have h1 : (∫ x, fee (a x) (b x) (r x) ∂μ) ≤
      (∫ x, fee (a x) (b x) (t x) ∂μ) + (e^2)⁻¹ * ∫ x, (a x+b x)*|r x-t x| ∂μ := by
    rw [← integral_const_mul,← integral_add (ht.cost he ha.finite hb.finite) (hi.const_mul _)]
    exact integral_mono (hr.cost he ha.finite hb.finite)
      ((ht.cost he ha.finite hb.finite).add (hi.const_mul _)) fun x ↦
        perturb (ha.nonneg x) (hb.nonneg x) he he' (ht.low x) (hr.low x)
  have h2 : (∫ x, r x ∂σ) ≤ (∫ x, t x ∂σ) + (e^2)⁻¹ * ∫ x, |r x-t x| ∂σ := by
    rw [← integral_const_mul,← integral_add (ht.integrable he) (hj.const_mul _)]
    refine integral_mono (hr.integrable he) ((ht.integrable he).add (hj.const_mul _)) fun x ↦ ?_
    have hu : 1 ≤ (e^2)⁻¹ := one_le_inv₀ (by positivity) |>.mpr (pow_le_one₀ he.le he')
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) hu))
  rw [control_value ha hb ht hr he,cost,cost]
  linarith

variable [MetricSpace Ω] [BorelSpace Ω] [ProperSpace Ω]

/-- At fixed limiting value z, the singular part contributes zero to
the infimum. This version does not require the base measure to be finite. -/
theorem approximate (hs : σ ⟂ₘ μ) (ha : Density μ a) (hb : Density μ b)
    (hz : 0 < z) (hη : 0 < η) :
    ∃ r : Ω → ℝ, Continuous r ∧ HasCompactSupport (fun x ↦ r x-z) ∧ (∀ x, 0 < r x) ∧
      cost μ σ a b r ≤ value μ a b + η := by
  let L := total μ σ a b
  let e := min (min z z⁻¹) (min 1 (η/(2*(1+|L|))))
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have h1 : e ≤ z := (min_le_left ..).trans (min_le_left ..)
  have h2 : z ≤ 1/e := by
    have hu : e ≤ z⁻¹ := (min_le_left ..).trans (min_le_right ..)
    rw [le_div_iff₀ he,mul_comm]
    rw [← one_div] at hu
    exact (le_div_iff₀ hz).mp hu
  have hl : e*L ≤ η/2 := by
    have hu : e ≤ η/(2*(1+|L|)) := (min_le_right ..).trans (min_le_right ..)
    have hv := (le_div_iff₀ (by positivity)).mp hu
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self L) he.le]
  let := finite_control σ ha hb
  obtain ⟨t,ht,hu⟩ := measurable_test hs ha hb he he'
  obtain ⟨r,hc,hk,hr,hd⟩ := patch (μ := control μ σ a b) ht he h1 h2
    (by positivity : 0 < η/2 * e^2)
  refine ⟨r,hc,hk,fun x ↦ he.trans_le (hr.low x),(cost_stable ha hb ht hr he he').trans ?_⟩
  have hh := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (e^2)⁻¹)
  rw [mul_comm (η/2),inv_mul_cancel_left₀ (by positivity)] at hh
  unfold L at hl
  linarith

end
end
end ConductorCutoffs.Affinity
