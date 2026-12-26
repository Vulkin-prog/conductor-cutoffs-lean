module

public import ConductorCutoffs.RegularSupport

/-! # Selection with the original pointwise weights of Lemma 6.1 -/

namespace ConductorCutoffs.Cells
open Real Finset Filter MeasureTheory Primes Profiles
open scoped ENNReal NNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} {P : Classes ι} {ν ξ : Profile ι} {y B ε δ η α θ : ℝ} {m n p : ℕ}
variable {t : Finset Cell} {k l : ι × Cell} {f : ι × Cell → ℝ}
open Resonator
variable {L : Finset (Probe ι)} {ρ r : ℝ} {a : Finset ℕ}
variable {G F : ι × Cell → ℝ → ℝ} {w : ι → ℝ → ℝ}
variable [Fintype ι]

variable {σ K : ℝ} {U : Set (Profile ι)}

/-- Lemma 6.1 for the pointwise weights of the paper. All cutoffs, the
two loss parameters and the constant in the absolute sum are fixed
before the exponent r tends up to the entropy. -/
theorem Regular.select (h : Regular ν B δ t G) (P : Classes ι)
    (hb : 1 < B) (hi : ∀ j, Integrable u (ν j : Measure Ray))
    (hθ : first ν < θ) (hθ' : θ < 1) (hσ : 0 < σ) (hη : 0 < η)
    (hu : IsOpen U) (hu' : ν ∈ U) :
    ∃ K, 0 < K ∧ ∀ r < magnitude P.b ν, ∀ᶠ y : ℝ in atTop,
      Pointwise P ν t G U y B θ σ η r K := by
  have H : InBudget ν := ⟨hi,(hθ.trans hθ').le⟩
  have hB := zero_lt_one.trans hb
  obtain ⟨L,ε,he,hw⟩ := neighborhood hu hu' 1
  obtain ⟨ρ,hρ,hh⟩ := exists_between (lt_min (lt_min (div_pos he two_pos) (div_pos hη two_pos))
    (div_pos (sub_pos.mpr hθ) (mul_pos two_pos hB)))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hh
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₁
  have h₅ : first ν + 2*ρ*B ≤ θ := by linarith [(lt_div_iff₀ (mul_pos two_pos hB)).mp h₂]
  obtain ⟨C,K,hk,hd⟩ := h.input P H
  refine ⟨2*K,by positivity,fun r hr ↦ ?_⟩
  obtain ⟨l,hl,hr'⟩ := hd r hr
  have hc := Resonator.select P C (2*(required B L).card) hB hk hl hθ'.le hσ hη hρ
  filter_upwards [eventually_gt_atTop 1,hr',hc,h.accuracy P L H hB hρ]
    with y hy hy' hs ht
  have hsub : group P t L G y B ρ ⊆ support (pool P t y) := filter_subset ..
  have hub (n : ℕ) (hn : n ∈ group P t L G y B ρ) :
      (n:ℝ) ≤ exp (θ*y) ∧ (omega n:ℝ) ≤ (mass ν+η)*S y^2 :=
    ⟨(ht n hn).upper h.toMesh hy (hsub hn) hB h₅,
      (ht n hn).count h.toMesh hy (hsub hn) (by linarith)⟩
  obtain ⟨a,D,ha,hc⟩ := hs hy' (signed_card P t L y B) (h.tests_bound H hB P L hy) hub
  refine ⟨a,D,ha.trans hsub,hc,fun n hn ↦ hw _ ?_ ?_⟩
  · have hp := zero_lt_one.trans hy
    exact unit_budget P (hc.positive hn) (hc.admissible n hn) hy
      ((hc.upper n hn).trans (exp_le_exp.mpr (mul_le_of_le_one_left hp.le hθ'.le)))
  exact fun c hc ↦ ((ht n (ha hn)).weak h.toMesh hy (hsub (ha hn)) c hc).trans (by linarith)

end
end
end ConductorCutoffs.Cells
