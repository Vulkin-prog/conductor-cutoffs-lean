module

public import ConductorCutoffs.ProfileDensity

/-! # Detecting infinite moments with compactly supported tests -/

namespace ConductorCutoffs.Profiles
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open scoped Topology

/-- Linear taper, equal to one up to `n+1`. -/
def trunc (n : ℕ) (x : Ray) := u x * min 1 (max 0 ((n:ℝ)+2-u x))

theorem trunc_cont (n : ℕ) : Continuous (trunc n) :=
  u_cont.mul (continuous_const.min (continuous_const.max (continuous_const.sub u_cont)))

theorem compact_preimage {B : ℝ} : IsCompact {x : Ray | u x ≤ B} := by
  have H := (isClosed_Ici (a := (1:ℝ))).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_Icc (a := (1:ℝ)) (b := B))
  have he : {x : Ray | u x ≤ B} = Subtype.val ⁻¹' Set.Icc (1:ℝ) B :=
    Set.ext fun x ↦ ⟨fun h ↦ ⟨u_ge x,h⟩,fun h ↦ h.2⟩
  exact he.symm ▸ H

theorem trunc_compact (n : ℕ) : HasCompactSupport (trunc n) := by
  refine HasCompactSupport.intro (compact_preimage (B := n+2)) fun x hx ↦ ?_
  have h : (n:ℝ)+2-u x ≤ 0 := sub_nonpos.mpr (le_of_not_ge hx)
  simp [trunc,max_eq_left h]

theorem trunc_nonneg (n : ℕ) (x : Ray) : 0 ≤ trunc n x :=
  mul_nonneg (u_pos x).le (le_min zero_le_one (le_max_left ..))

theorem trunc_le (n : ℕ) (x : Ray) : trunc n x ≤ u x :=
  mul_le_of_le_one_right (u_pos x).le (min_le_left ..)

theorem trunc_lim (x : Ray) : Tendsto (fun n ↦ trunc n x) atTop (𝓝 (u x)) := by
  apply EventuallyEq.tendsto
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (u x))] with n hn
  have h : 1 ≤ max 0 ((n:ℝ)+2-u x) := le_max_of_le_right (by linarith)
  simp [trunc,min_eq_left h]

theorem trunc_integrable (n : ℕ) (μ : Measure Ray) [IsFiniteMeasure μ] :
    Integrable (trunc n) μ :=
  (trunc_cont n).integrable_of_hasCompactSupport (trunc_compact n)

/-- Fatou rules out infinite first moments. -/
theorem finite_of_trunc_bound {μ : Measure Ray} [IsFiniteMeasure μ] {M : ℝ}
    (h : ∀ n, (∫ x, trunc n x ∂μ) ≤ M) : Integrable u μ := by
  refine ⟨u_meas.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ (u_pos x).le)]
  have H := lintegral_liminf_le (μ := μ) (u := atTop) fun n ↦
    (trunc_cont n).measurable.ennreal_ofReal
  have he (x : Ray) : liminf (fun n ↦ ENNReal.ofReal (trunc n x)) atTop =
      ENNReal.ofReal (u x) := (ENNReal.tendsto_ofReal (trunc_lim x)).liminf_eq
  simp only [he] at H
  refine lt_of_le_of_lt (H.trans ?_) (ENNReal.ofReal_lt_top (r := M))
  rw [← liminf_const (f := atTop (α := ℕ)) (ENNReal.ofReal M)]
  refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal (trunc_integrable n μ)
    (ae_of_all _ (trunc_nonneg n))]
  exact ENNReal.ofReal_le_ofReal (h n)

theorem trunc_integral_lim {μ : Measure Ray} (h : Integrable u μ) :
    Tendsto (fun n ↦ ∫ x, trunc n x ∂μ) atTop (𝓝 (moment μ)) := by
  refine tendsto_integral_of_dominated_convergence u
    (fun n ↦ (trunc_cont n).measurable.aestronglyMeasurable) h
    (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ trunc_lim)
  rw [Real.norm_of_nonneg (trunc_nonneg n x)]
  exact trunc_le n x

variable {ι : Type*} [Fintype ι]

def truncated (n : ℕ) (ν : Profile ι) := ∑ j, ∫ x, trunc n x ∂(ν j : Measure Ray)

theorem inBudget_iff {ν : Profile ι} {M : ℝ} :
    InBudget ν M ↔ ∀ n, truncated n ν ≤ M := by
  constructor
  · intro h n
    exact le_trans (Finset.sum_le_sum fun j _ ↦
      integral_mono (trunc_integrable n _) (h.1 j) (trunc_le n)) h.2
  · intro h
    have hi (j : ι) : Integrable u (ν j) := by
      refine finite_of_trunc_bound (M := M) fun n ↦ le_trans ?_ (h n)
      exact Finset.single_le_sum (f := fun i ↦ ∫ x, trunc n x ∂(ν i : Measure Ray))
        (fun _ _ ↦ integral_nonneg (trunc_nonneg n)) (Finset.mem_univ _)
    refine ⟨hi,le_of_tendsto (x := atTop) (f := fun n ↦ truncated n ν) ?_ (Eventually.of_forall h)⟩
    exact tendsto_finsetSum _ (fun j _ ↦ trunc_integral_lim (hi j))

theorem closed_budget (M : ℝ) : IsClosed {ν : Profile ι | InBudget ν M} := by
  simp_rw [inBudget_iff,Set.ofPred_forall]
  refine isClosed_iInter fun n ↦ isClosed_le ?_ continuous_const
  exact continuous_finsetSum _ fun j _ ↦
    (compact_test (trunc_cont n) (trunc_compact n)).comp (continuous_apply j)

end
end
end ConductorCutoffs.Profiles
