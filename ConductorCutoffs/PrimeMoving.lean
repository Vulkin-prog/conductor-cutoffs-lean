module

public import ConductorCutoffs.PrimeTail
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Limits with moving upper endpoints, and uniform upper bounds without a cutoff condition -/

namespace ConductorCutoffs.Primes
open MeasureTheory Real Filter Finset
open scoped ENNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {P : Set ℕ} {y A B b C D ε L : ℝ} {f : ℝ → ℝ}

theorem Density.moving_estimate (hp : Density P b) (hb : 0 ≤ b)
    (hf : ∀ x, 1 ≤ x → 0 ≤ f x) (hg : ∀ x, 1 ≤ x → f x ≤ D/x) (hd : 0 ≤ D)
    (hc : ContinuousOn f (Set.Ici 1))
    (hl : Tendsto (fun A ↦ b*area 1 A f) atTop (𝓝 L)) (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ y : ℝ in atTop,
      (∀ B, sample P y 1 B f ≤ L+ε) ∧ (∀ B, A ≤ B → L-ε ≤ sample P y 1 B f) := by
  have he' : 0 < ε/3 := by positivity
  obtain ⟨A,h1,ha,hA⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((Metric.tendsto_nhds.mp hl _ he').and
      (((tendsto_const_nhds (x := 2*D*dyadCost b)).div_atTop
        (tendsto_id (α := ℝ))).eventually (gt_mem_nhds he')))).exists
  have H := hp.sample_limit hb le_rfl h1 (hc.mono Set.Icc_subset_Ici_self)
  refine ⟨A,h1,?_⟩
  filter_upwards [hp.tail hb hf hg hd,Metric.tendsto_nhds.mp H _ he',
    eventually_gt_atTop (1:ℝ)] with y hy hu hy'
  rw [Real.dist_eq,abs_lt] at ha hu
  change 2*D*dyadCost b/A < ε/3 at hA
  constructor
  · intro B
    rcases le_total A B with h|h
    · rw [sample_split hy'.le h1 h]
      linarith [hy A h1 B]
    · exact (sample_mono_end hy' le_rfl hf h).trans (by linarith)
  · intro B h
    exact le_trans (by linarith : L-ε ≤ sample P y 1 A f) (sample_mono_end hy' le_rfl hf h)

theorem Density.moving_limit {α : Type*} {l : Filter α} {Y U : α → ℝ}
    (hp : Density P b) (hb : 0 ≤ b)
    (hf : ∀ x, 1 ≤ x → 0 ≤ f x) (hg : ∀ x, 1 ≤ x → f x ≤ D/x) (hd : 0 ≤ D)
    (hc : ContinuousOn f (Set.Ici 1))
    (hl : Tendsto (fun A ↦ b*area 1 A f) atTop (𝓝 L))
    (hy : Tendsto Y l atTop) (hu : Tendsto U l atTop) :
    Tendsto (fun i ↦ sample P (Y i) 1 (U i) f) l (𝓝 L) := by
  refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
  obtain ⟨A,_,hA⟩ := hp.moving_estimate hb hf hg hd hc hl (half_pos he)
  filter_upwards [hy.eventually hA,hu.eventually (eventually_ge_atTop A)] with i hi hi'
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hi.1 (U i),hi.2 (U i) hi']

theorem area_limit (b : ℝ) (hi : IntegrableOn (fun x ↦ f x / x) (Set.Ici 1)) :
    Tendsto (fun A ↦ b*area 1 A f) atTop (𝓝 (b*∫ x in Set.Ici 1, f x/x)) := by
  rw [integral_Ici_eq_integral_Ioi]
  exact (intervalIntegral_tendsto_integral_Ioi 1
    (hi.mono_set Set.Ioi_subset_Ici_self) tendsto_id).const_mul b

end
end
end ConductorCutoffs.Primes
