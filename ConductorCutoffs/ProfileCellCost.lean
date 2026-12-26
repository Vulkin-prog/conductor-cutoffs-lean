module

public import ConductorCutoffs.ProfileMesh

/-! # The logarithmic size of one cell and the mass of its continuous part -/

namespace ConductorCutoffs.Cells
open Real Finset Filter MeasureTheory Primes Profiles
open scoped ENNReal NNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

def Cell.width (i : Cell) := log i.b - log i.a

theorem Cell.width_pos (i : Cell) : 0 < i.width :=
  sub_pos.mpr (log_lt_log (zero_lt_one.trans_le i.one) i.strict)

theorem Cell.indicator (i : Cell) :
    i.region.indicator (fun x ↦ (u x)⁻¹) =
      fun x : Ray ↦ (Set.Ico i.a i.b).indicator (fun z : ℝ ↦ z⁻¹) x.val := by
  funext x
  exact Set.indicator_comp_right (s := Set.Ico i.a i.b) (g := fun z : ℝ ↦ z⁻¹)
    (Subtype.val : Ray → ℝ)

theorem Cell.logarithmic (i : Cell) :
    (∫ x in i.region, (u x)⁻¹ ∂length) = i.width := by
  have ha := zero_lt_one.trans_le i.one
  have hb := ha.trans i.strict
  have hi : Set.Ico i.a i.b ⊆ Set.Ici 1 := fun _ h ↦ i.one.trans h.1
  have he : (0:ℝ) ∉ Set.uIcc i.a i.b := by
    rw [Set.uIcc_of_le i.strict.le]
    exact fun h ↦ ha.not_ge h.1
  rw [← integral_indicator i.meas,i.indicator,length,
    integral_subtype_comap measurableSet_Ici ((Set.Ico i.a i.b).indicator (fun z : ℝ ↦ z⁻¹)),
    setIntegral_indicator measurableSet_Ico,Set.inter_eq_right.mpr hi,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le i.strict.le,integral_inv he,log_div hb.ne' ha.ne',width]

theorem Cell.finite (i : Cell) : IntegrableOn (fun x ↦ (u x)⁻¹) i.region length := by
  have ha := zero_lt_one.trans_le i.one
  have hi : Set.Ico i.a i.b ⊆ Set.Ici 1 := fun _ h ↦ i.one.trans h.1
  have hc : ContinuousOn (fun z : ℝ ↦ z⁻¹) (Set.Icc i.a i.b) :=
    continuousOn_id.inv₀ (fun _ hx ↦ (ha.trans_le hx.1).ne')
  rw [← integrable_indicator_iff i.meas,i.indicator,length]
  refine (integrableOn_iff_comap_subtypeVal (μ := (MeasureTheory.volume : Measure ℝ))
    (f := (Set.Ico i.a i.b).indicator (fun z : ℝ ↦ z⁻¹))
    (s := Set.Ici 1) measurableSet_Ici).mp ?_
  rw [integrableOn_indicator_iff measurableSet_Ico.nullMeasurableSet,
    Set.inter_eq_left.mpr hi]
  exact hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

theorem Cell.continuous_le (i : Cell) (μ : Measure Ray) [IsFiniteMeasure μ] :
    (∫ x in i.region, g μ x ∂length) ≤ μ.real i.region := by
  have h : (length.withDensity (μ.rnDeriv length)).real i.region =
      ∫ x in i.region, g μ x ∂length :=
    withDensity_real_apply_eq_integral (μ.measurable_rnDeriv length).aemeasurable
      ((μ.rnDeriv_lt_top length).mono (fun _ hx _ ↦ hx)) i.meas.nullMeasurableSet
  rw [← h,measureReal_def,measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top μ _) (μ.withDensity_rnDeriv_le length i.region)

theorem cauchy {μ : Measure Ray} {f k : Ray → ℝ}
    (hf : Integrable f μ) (hk : Integrable k μ) (hn : ∀ x, 0 ≤ f x) (hp : ∀ x, 0 ≤ k x) :
    (∫ x, √(f x)*√(k x) ∂μ) ≤ √(∫ x, f x ∂μ) * √(∫ x, k x ∂μ) := by
  have h (g : Ray → ℝ) (hg : Integrable g μ) (h₀ : ∀ x, 0 ≤ g x) :
      MemLp (fun x ↦ √(g x)) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num,
      memLp_two_iff_integrable_sq (continuous_sqrt.comp_aestronglyMeasurable hg.1)]
    simpa only [fun x ↦ sq_sqrt (h₀ x)] using hg
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ (fun x ↦ sqrt_nonneg (f x))) (ae_of_all _ (fun x ↦ sqrt_nonneg (k x)))
    (h f hf hn) (h k hk hp)
  simpa only [Real.rpow_two,fun x ↦ sq_sqrt (hn x),fun x ↦ sq_sqrt (hp x),
    ← sqrt_eq_rpow] using H

theorem Cell.affinity (i : Cell) (μ : Measure Ray) [IsFiniteMeasure μ]
    {b : ℝ} (hb : 0 < b) :
    (∫ x in i.region, √(b*g μ x/u x) ∂length) ≤ √(μ.real i.region * (b*i.width)) := by
  have hg : IntegrableOn (g μ) i.region length :=
    Measure.integrableOn_toReal_rnDeriv (measure_ne_top μ _)
  have he : (fun x ↦ √(b*g μ x/u x)) = (fun x ↦ √(g μ x)*√(b*(u x)⁻¹)) := by
    funext x
    rw [← sqrt_mul (g_nonneg μ x)]
    ring_nf
  rw [he]
  refine (cauchy hg (i.finite.const_mul b) (g_nonneg μ)
    (fun x ↦ mul_nonneg hb.le (inv_nonneg.mpr (u_pos x).le))).trans ?_
  rw [integral_const_mul,i.logarithmic,sqrt_mul measureReal_nonneg]
  exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt (i.continuous_le μ)) (sqrt_nonneg _)

end
end
end ConductorCutoffs.Cells
