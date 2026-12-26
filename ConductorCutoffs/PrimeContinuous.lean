module

public import ConductorCutoffs.PrimeCoordinates

/-! # Continuous test functions in fixed logarithmic windows -/

namespace ConductorCutoffs.Primes
open MeasureTheory Real Filter Finset
open scoped ENNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {P : Set ℕ} {A B C b ε δ : ℝ} {f : ℝ → ℝ}

def Good (P : Set ℕ) (b ε : ℝ) (f : ℝ → ℝ) (A B : ℝ) :=
  ∀ᶠ y : ℝ in atTop,
    |sample P y A B f - b*area A B f| ≤ (2*b+1)*ε*(log B-log A)

theorem good_self (P : Set ℕ) (b ε : ℝ) (f : ℝ → ℝ) (A : ℝ) : Good P b ε f A A := by
  refine Eventually.of_forall fun y ↦ ?_
  simp [sample,window,between,area]

theorem Good.join (h1 : Good P b ε f A B) (h2 : Good P b ε f B C)
    (ha : 1 ≤ A) (hab : A ≤ B) (hbc : B ≤ C) (hf : ContinuousOn f (Set.Icc A C)) :
    Good P b ε f A C := by
  have hp := zero_lt_one.trans_le ha
  have he : area A C f = area A B f + area B C f :=
    (intervalIntegral.integral_add_adjacent_intervals
      (area_finite hp hab (hf.mono (Set.Icc_subset_Icc_right hbc)))
      (area_finite (hp.trans_le hab) hbc (hf.mono (Set.Icc_subset_Icc_left hab)))).symm
  filter_upwards [h1,h2,eventually_ge_atTop (1:ℝ)] with y h h' hy
  rw [sample_split hy hab hbc,he,abs_le]
  have hl := abs_le.mp h
  have hu := abs_le.mp h'
  constructor <;> linarith

theorem Density.local_good (hd : Density P b) (hb : 0 ≤ b) (he : 0 < ε)
    (ha : 1 ≤ A) (hab : A ≤ B) (hf : ContinuousOn f (Set.Icc A B))
    (h : ∀ t ∈ Set.Icc A B, |f t-f A| < ε) : Good P b ε f A B := by
  obtain rfl|hlt := hab.eq_or_lt
  · exact good_self ..
  have hp := zero_lt_one.trans_le ha
  have hl := sub_pos.mpr (log_lt_log hp hlt)
  have hc (t : ℝ) (ht : t ∈ Set.Icc A B) : f A-ε ≤ f t ∧ f t ≤ f A+ε := by
    have := abs_lt.mp (h t ht)
    constructor <;> linarith
  have h1 := area_mono (f := fun _ ↦ f A-ε) hp hab continuousOn_const hf (fun t ht ↦ (hc t ht).1)
  have h2 := area_mono (g := fun _ ↦ f A+ε) hp hab hf continuousOn_const (fun t ht ↦ (hc t ht).2)
  rw [area_const hp (hp.trans_le hab)] at h1 h2
  have hu := (hd.window_lim ha hab).const_mul (f A+ε)
  have ht := (hd.window_lim ha hab).const_mul (f A-ε)
  have hu' : (f A+ε)*(b*(log B-log A)) < b*area A B f+(2*b+1)*ε*(log B-log A) := by
    linarith [mul_le_mul_of_nonneg_left h1 hb,mul_pos he hl]
  have ht' : b*area A B f-(2*b+1)*ε*(log B-log A) < (f A-ε)*(b*(log B-log A)) := by
    linarith [mul_le_mul_of_nonneg_left h2 hb,mul_pos he hl]
  filter_upwards [hu.eventually (gt_mem_nhds hu'),ht.eventually (lt_mem_nhds ht'),
    eventually_gt_atTop (1:ℝ)] with y hy hy' hh
  have hs := sample_bounds (P := P) hh hc
  rw [abs_le]
  constructor <;> linarith [hs.1,hs.2]

theorem Density.good (hd : Density P b) (hb : 0 ≤ b) (he : 0 < ε)
    (ha : 1 ≤ A) (hab : A ≤ B) (hf : ContinuousOn f (Set.Icc A B)) :
    Good P b ε f A B := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) ε he
  suffices H : ∀ n : ℕ, ∀ C ∈ Set.Icc A B, B-C < n*(δ/2) → Good P b ε f C B by
    obtain ⟨n,hn⟩ := exists_nat_gt ((B-A)/(δ/2))
    exact H n A ⟨le_rfl,hab⟩ ((div_lt_iff₀ (half_pos hδ)).mp hn)
  intro n
  induction n with
  | zero =>
    intro C hc hw
    push_cast at hw
    linarith [hc.2]
  | succ n ih =>
    intro C hc hw
    rw [Nat.cast_succ] at hw
    by_cases h : B-C < δ
    · refine hd.local_good hb he (ha.trans hc.1) hc.2
        (hf.mono (Set.Icc_subset_Icc_left hc.1)) fun t ht ↦ ?_
      rw [← Real.dist_eq]
      refine hu t ⟨hc.1.trans ht.1,ht.2⟩ C hc ?_
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
    · let D := C + δ/2
      have hcd : C ≤ D := le_add_of_nonneg_right (half_pos hδ).le
      have hdb : D ≤ B := by unfold D; linarith
      have hlt : D-C < δ := by unfold D; linarith
      have hrest : B-D < n*(δ/2) := by unfold D; linarith
      have hsub := hf.mono (Set.Icc_subset_Icc_left hc.1)
      refine Good.join (hd.local_good hb he (ha.trans hc.1) hcd
        (hsub.mono (Set.Icc_subset_Icc_right hdb)) ?_) (ih D ⟨hc.1.trans hcd,hdb⟩ hrest)
        (ha.trans hc.1) hcd hdb hsub
      intro t ht
      rw [← Real.dist_eq]
      refine hu t ⟨hc.1.trans ht.1,ht.2.trans hdb⟩ C hc ?_
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]

theorem Density.sample_limit (hd : Density P b) (hb : 0 ≤ b) (ha : 1 ≤ A) (hab : A ≤ B)
    (hf : ContinuousOn f (Set.Icc A B)) :
    Tendsto (fun y : ℝ ↦ sample P y A B f) atTop (𝓝 (b*area A B f)) := by
  refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
  let r := (2*b+1)*(log B-log A)
  have hr : 0 ≤ r := mul_nonneg (by positivity)
    (sub_nonneg.mpr (log_le_log (zero_lt_one.trans_le ha) hab))
  let η := ε/(1+r)
  have hη : 0 < η := by unfold η; positivity
  have heq : η*(1+r) = ε := div_mul_cancel₀ _ (by positivity)
  have hh : η*r < ε := by linarith
  filter_upwards [hd.good hb hη ha hab hf] with y hy
  rw [Real.dist_eq]
  exact hy.trans_lt (by unfold r at hh; linarith)

end
end
end ConductorCutoffs.Primes
