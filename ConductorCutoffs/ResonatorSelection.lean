module

public import ConductorCutoffs.ResonatorChoice

/-! # Uniform selection from any family with the prescribed size and gain -/

namespace ConductorCutoffs.Resonator
open Real Finset Filter Primes
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {s a b : Finset ℕ} {m n p : ℕ} {R : ℕ → ℝ} {y z : ℝ}
variable {η B C σ θ t A D ε : ℝ}
variable {ι : Type*} {P : Classes ι}
variable {F K L h c δ : ℝ} {T : Finset (ℕ → ℝ)}

theorem select (P : Classes ι) (C : ℝ) (N : ℕ) (hb : 0 < B) (hk : 0 < K)
    (hh : h < L) (hθ : θ ≤ 1) (hs : 0 < σ) (he : 0 < η) (hd : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, ∀ {s : Finset ℕ} {R : ℕ → ℝ} {T : Finset (ℕ → ℝ)} {A : ℝ},
      Data P y B C K L s R → T.card ≤ N → (∀ f ∈ T, ∀ p ∈ s, |f p| ≤ 1) →
      (∀ n ∈ retained s R T (δ*S y^2), (n:ℝ) ≤ exp (θ*y) ∧ (omega n:ℝ) ≤ A*S y^2) →
      ∃ (a : Finset ℕ) (D : ℝ), a ⊆ retained s R T (δ*S y^2) ∧
        Chosen P y B θ σ η A h (saving B σ) (2*K) D a (coeff s R) := by
  obtain ⟨ε,hε,hl⟩ := loss_tolerance hh
  filter_upwards [clean_lower (ι := ι) C K hd hε N,absorb_loss hl,
    distant_bound P hb hs hk,far_small (saving_pos hb hs) h,tall_small he h K,
    eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop (C^2))]
    with y h₁ h₂ h₃ h₄ h₅ hy hc s R T A H hn hf hub
  have hp := zero_lt_one.trans hy
  have hv := h₁ H hn hf
  have hsup := clean_sub s R T y δ
  have hr : clean s R T y δ ⊆ retained s R T (δ*S y^2) := filter_subset ..
  have hu : ∀ n ∈ clean s R T y δ, 0 < n ∧ (n:ℝ) ≤ exp y :=
    fun n h ↦ ⟨H.pos (hsup h),(hub n (hr h)).1.trans (exp_le_exp.mpr
      (mul_le_of_le_one_left hp.le hθ))⟩
  obtain ⟨a,D,ha,hne,hsl,hw⟩ := partition hy hu (coeff s R)
    (lt_of_lt_of_le (by positivity) hv)
  have hr' := ha.trans hr
  have ha' := ha.trans hsup
  have hpos : ∀ n ∈ a, 0 < coeff s R n := fun _ h ↦ (mem_filter.mp (ha h)).2
  have habs := H.absolute ha'
  have hfar := h₃ H ha'
  refine ⟨a,D,hr',hne,hsl,fun n h ↦ (hub n (hr' h)).1,
    fun _ h ↦ H.sq (ha' h),fun _ h ↦ H.admissible (ha' h),
    fun _ h p h₀ ↦ ⟨H.low p (H.sub (ha' h) h₀),H.high p (H.sub (ha' h) h₀)⟩,
    hpos,?_,?_,habs,hfar,?_⟩
  · exact (sum_le_sum_of_subset_of_nonneg ha' (fun _ _ _ ↦ sq_nonneg _)).trans_eq
      (normalized H.primes R)
  · intro n h
    exact H.max_weight hy hc (ha' h) (hub n (hr' h)).2
      (zero_lt_one.trans_le hsl.lower) (hsl.range n h).1
  · exact keep_bound hy (fun n h ↦ (hpos n h).le) habs hfar h₄ h₅ h₂ (hv.trans hw)

end
end
end ConductorCutoffs.Resonator
