module

public import ConductorCutoffs.TileScheme

/-! # Selection at an arbitrary finite profile, including singular measures -/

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

theorem scale_choice {v : ℝ} (hr : r < v) (he : 0 < ε) :
    ∃ α, 0 < α ∧ α < 1 ∧ 1-α ≤ ε ∧ r < √α*v := by
  have hh : Tendsto (fun α ↦ √α*v) (𝓝[<] (1:ℝ)) (𝓝 v) := by
    simpa using (continuous_sqrt.continuousWithinAt (x := (1:ℝ))
      (s := Set.Iio 1) |>.tendsto.mul_const v)
  have he' : 1-ε < 1 := sub_lt_self _ he
  obtain ⟨α,⟨⟨ha,hb⟩,hc⟩,hd⟩ := ((((hh.eventually (lt_mem_nhds hr)).and
    ((lt_mem_nhds he').filter_mono nhdsWithin_le_nhds)).and
    ((lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  exact ⟨α,hc,hd,by linarith,ha⟩

theorem tolerance_choice (ha : 0 < α) (ha' : α < 1) :
    ∃ θ δ, 0 < θ ∧ θ < 1 ∧ 0 < δ ∧ α*(1+δ) < θ := by
  obtain ⟨θ,hθ,hθ'⟩ := exists_between ha'
  obtain ⟨d,hd,hd'⟩ := exists_between (sub_pos.mpr hθ)
  refine ⟨θ,d/α,ha.trans hθ,hθ',by positivity,?_⟩
  rw [mul_add,mul_one,mul_div_cancel₀ _ ha.ne']
  linarith

variable [Fintype ι] {O : Set (Profile ι)}

theorem truncation_choice (P : Classes ι) (hi : InBudget ν) (he : 0 < ε)
    (hr : r < √α*magnitude P.b ν) :
    ∃ B, 1 < B ∧ 1/B ≤ ε ∧ r < √α * truncated ν P.b B := by
  have hh := ((truncated_limit P hi).const_mul (√α)).eventually (lt_mem_nhds hr)
  have hl := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (show Tendsto (fun x : ℝ ↦ x) atTop atTop from tendsto_id)
  obtain ⟨B,⟨hB,hB'⟩,h⟩ := (((eventually_gt_atTop 1).and
    (hl.eventually (gt_mem_nhds he))).and hh).exists
  exact ⟨B,hB,hB'.le,h⟩

/-- Selection at every open neighborhood and every strictly smaller
exponent. The external parameter ξ controls both σ and η. -/
theorem selection (P : Classes ι) (hi : InBudget ν) (ho : IsOpen O) (ho' : ν ∈ O)
    (hr : r < magnitude P.b ν) {ξ : ℝ} (hx : 0 < ξ) :
    ∃ B θ σ η K, 1 < B ∧ 0 < θ ∧ θ < 1 ∧ 0 < σ ∧ θ+σ < 1 ∧ σ < ξ ∧
      0 < η ∧ η < ξ ∧ 0 < K ∧
      ∀ᶠ y : ℝ in atTop, Selected P ν O y B θ σ η r K := by
  obtain ⟨L,τ,ht,hweak⟩ := stable_tests P ho ho'
  obtain ⟨ε,he,he'⟩ := exists_between (lt_min (div_pos ht (by norm_num : (0:ℝ)<7))
    (by norm_num : (0:ℝ)<1/2))
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he'
  obtain ⟨η,hη,hη'⟩ := exists_between (lt_min hx (div_pos ht two_pos))
  obtain ⟨hη₁,hη₂⟩ := lt_min_iff.mp hη'
  obtain ⟨α,ha,ha',hα,hr'⟩ := scale_choice hr he
  obtain ⟨θ,δ,hθ,hθ',hd,hd'⟩ := tolerance_choice ha ha'
  obtain ⟨σ,hs,hs'⟩ := exists_between (lt_min hx (sub_pos.mpr hθ'))
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hs'
  obtain ⟨B,hB,hB',hr''⟩ := truncation_choice P hi he hr'
  have hb := zero_lt_one.trans hB
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between (lt_min (lt_min he (div_pos hη two_pos))
    (div_pos (sub_pos.mpr hd') (mul_pos two_pos hb)))
  obtain ⟨hh,hρ₃⟩ := lt_min_iff.mp hρ'
  obtain ⟨hρ₁,hρ₂⟩ := lt_min_iff.mp hh
  obtain ⟨t,hm,hg⟩ := gentle_mesh hB.le hd L he
  have h : Scheme P ν t L O r B θ α δ ε ρ η := by
    refine ⟨hm,hg,?_,hi,hb,hB',by linarith,hd.le,⟨ha.le,ha'.le⟩,hα,hr'',?_,
      hθ'.le,hρ,hρ₁.le,by linarith⟩
    · intro y n hn H
      exact (hweak y n hn fun c hc ↦ (H c hc).trans (by linarith)).mono (by linarith)
    linarith [(lt_div_iff₀ (mul_pos two_pos hb)).mp hρ₃]
  obtain ⟨K,hk,H⟩ := h.select hs
  exact ⟨B,θ,σ,η,K,hB,hθ,hθ',hs,by linarith,hs₁,hη,hη₁,hk,H⟩

end
end
end ConductorCutoffs.Cells
