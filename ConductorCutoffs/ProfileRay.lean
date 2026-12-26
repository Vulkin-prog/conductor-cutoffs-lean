module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

/-! # Weak profiles on the closed half-line -/

namespace ConductorCutoffs.Profiles
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

abbrev Ray := Set.Ici (1:ℝ)

instance : ProperSpace Ray := ProperSpace.of_isClosed isClosed_Ici

def length : Measure Ray := (volume : Measure ℝ).comap Subtype.val

instance : SigmaFinite length := by unfold length; infer_instance

def u (x : Ray) := x.val
theorem u_ge (x : Ray) : 1 ≤ u x := x.property
theorem u_pos (x : Ray) : 0 < u x := zero_lt_one.trans_le (u_ge x)
theorem u_cont : Continuous u := continuous_subtypeVal
theorem u_meas : Measurable u := u_cont.measurable

def reference (b : ℝ) (x : Ray) := b / u x ^ 2
theorem reference_rpow (b : ℝ) (x : Ray) : reference b x = b * u x ^ (-2:ℝ) := by
  rw [reference,Real.rpow_neg (u_pos x).le,Real.rpow_two,div_eq_mul_inv]

theorem reference_finite (b : ℝ) : Integrable (reference b) length := by
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) (show (0:ℝ) < 1 by norm_num)
  have hc : IntegrableOn (fun a : ℝ ↦ a ^ (-2:ℝ)) (Set.Ici 1) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hi
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ici] at hc
  rw [funext (reference_rpow b)]
  exact hc.const_mul b

theorem reference_mass (b : ℝ) : (∫ x, reference b x ∂length) = b := by
  simp_rw [reference_rpow,integral_const_mul,u,length]
  rw [integral_subtype_comap measurableSet_Ici (fun a : ℝ ↦ a ^ (-2:ℝ)),
    integral_Ici_eq_integral_Ioi,integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
  norm_num

abbrev Profile (ι : Type*) := ι → FiniteMeasure Ray

def moment (μ : Measure Ray) := ∫ x, u x ∂μ

def first {ι : Type*} [Fintype ι] (ν : Profile ι) := ∑ j, moment (ν j)

def InBudget {ι : Type*} [Fintype ι] (ν : Profile ι) (M : ℝ := 1) : Prop :=
  (∀ j, Integrable u (ν j)) ∧ first ν ≤ M

theorem compact_test {w : Ray → ℝ} (hc : Continuous w) (hk : HasCompactSupport w) :
    Continuous (fun μ : FiniteMeasure Ray ↦ ∫ x, w x ∂(μ : Measure Ray)) :=
  FiniteMeasure.continuous_integral (ofCompactSupport w hc hk)

end
end
end ConductorCutoffs.Profiles
