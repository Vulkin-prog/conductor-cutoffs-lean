module

public import ConductorCutoffs.ProfileMoment
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Weak compactness of every bounded first-moment set -/

namespace ConductorCutoffs.Profiles
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open scoped NNReal Topology

theorem finite_real (μ : FiniteMeasure Ray) (s : Set Ray) :
    (μ : Measure Ray).real s = (μ s : ℝ) := by
  rw [measureReal_def,← μ.ennreal_coeFn_eq_coeFn_toMeasure s,ENNReal.coe_toReal]

theorem mass_le_moment {μ : FiniteMeasure Ray} (h : Integrable u μ) :
    (μ.mass : ℝ) ≤ moment μ := by
  have H := integral_mono (integrable_const (1:ℝ)) h u_ge
  rw [integral_const,smul_eq_mul,mul_one,measureReal_def,← FiniteMeasure.ennreal_mass,
    ENNReal.coe_toReal] at H
  exact H

theorem tail_moment {μ : FiniteMeasure Ray} (h : Integrable u μ) (B : ℝ) (hB : 0 < B) :
    (μ {x | u x ≤ B}ᶜ : ℝ) ≤ moment μ/B := by
  rw [le_div_iff₀ hB,mul_comm,← finite_real]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hB.le)
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x ↦ (u_pos x).le) h B)
  refine measureReal_mono ?_
  intro x hx
  change ¬ u x ≤ B at hx
  exact le_of_not_ge hx

theorem moment_le_first {ι : Type*} [Fintype ι] (ν : Profile ι) (j : ι) :
    moment (ν j) ≤ first ν :=
  Finset.single_le_sum (f := fun i ↦ moment (ν i))
    (fun _ _ ↦ integral_nonneg (fun x ↦ (u_pos x).le)) (Finset.mem_univ _)

/-- The closed moment constraint is contained in a finite product of
Prokhorov compact sets. No moment assumption on the ambient space is used. -/
theorem compact_budget {ι : Type*} [Fintype ι] (M : ℝ) :
    IsCompact {ν : Profile ι | InBudget ν M} := by
  let C := M.toNNReal
  let d (n : ℕ) := C / (n+1)
  let K (n : ℕ) := {x : Ray | u x ≤ (n:ℝ)+1}
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [d,div_eq_mul_inv,one_mul,mul_zero] using
      (tendsto_const_nhds (x := C)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have hc := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le (K := K) C hd
    (fun _ ↦ compact_preimage) (Or.inl inferInstance)
  refine (isCompact_pi_infinite (fun _ : ι ↦ hc)).of_isClosed_subset (closed_budget M) ?_
  intro ν h j
  have hj := (moment_le_first ν j).trans (h.2.trans (Real.le_coe_toNNReal _))
  refine ⟨NNReal.coe_le_coe.mp ((mass_le_moment (h.1 j)).trans hj),fun n ↦ ?_⟩
  unfold d K
  rw [← NNReal.coe_le_coe,NNReal.coe_div,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
  exact (tail_moment (h.1 j) _ (by positivity)).trans (div_le_div_of_nonneg_right hj (by positivity))

end
end
end ConductorCutoffs.Profiles
