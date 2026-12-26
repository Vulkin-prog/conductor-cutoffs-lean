module

public import ConductorCutoffs.TiltedMean
public import ConductorCutoffs.EulerLemma
public import ConductorCutoffs.LogRate

/-! # Uniformity at the upper edge of a conductor block -/

namespace ConductorCutoffs.Tilted
open Real Finset Filter FreeNumerator FreeNumerator.Conduct Sieve Proj
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Primes Profiles Euler
open scoped Topology
variable {ι : Type*} [Fintype ι] (P : Classes ι) (W : Trial ι) {A ε y X M N F D Q : ℝ}
    {z : Data} {u : Region}

theorem doubled (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ {f : ℕ}, 0 < f → (f:ℝ) ≤ 2*exp y →
      Euler.J (mainWeight P W y) f * perturb P W y f ≤ exp ((W.z+ε)*S y) := by
  have hz := W.pos
  let δ := ε / (2*W.z)
  have hd : 0 < δ := by unfold δ; positivity
  have ht := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hd)
  filter_upwards [rootMass_small (show 0 < ε/8 by positivity),eventually_gt_atTop 1,
    ht.eventually (eventually_ge_atTop 2)] with y h hy hh f hf h₂
  have hu : (f:ℝ) ≤ exp ((δ+1)*y) := by
    rw [add_mul,one_mul,exp_add]
    exact h₂.trans (mul_le_mul_of_nonneg_right hh (exp_pos y).le)
  refine (J_cancel_at P W hy hf hu).trans (exp_le_exp.mpr ?_)
  have ha : W.z*(δ+1) = ε/2 + W.z := by unfold δ; field_simp
  rw [ha]
  linarith

theorem prices (hA : 0 < A) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ {X N : ℝ}, X ≤ (exp y)^A → N ≤ X →
      Prices P.admissible (mainWeight P W y) (perturb P W y) X N (exp y)
        (exp ((W.z+ε)*S y)) (exp ((I P.b W + 2*ε)*S y)) := by
  filter_upwards [doubled P W he,euler P W hA he] with y hf hu X N hx hn
  refine ⟨P.down,main_tilt P W y,perturb_tilt P W y,exp_pos _,exp_pos _,hf,?_⟩
  obtain ⟨h₁,h₂⟩ := hu.2 hx hn
  exact (mul_le_mul h₁ h₂ (D₂_nonneg ..) (exp_pos _).le).trans_eq (by
    rw [← exp_add]
    ring_nf)

theorem power_small {K : ℝ} (hK : 0 < K) (k : ℕ) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, (K*y)^k ≤ exp (ε*S y) := by
  have h : Tendsto (fun y ↦ (k:ℝ) * (log K / S y + log y / S y)) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := log K)).div_atTop S_top).add log_div_S).const_mul (k:ℝ)
  filter_upwards [h.eventually (gt_mem_nhds he),eventually_gt_atTop 1] with y hy hy'
  have hp := zero_lt_one.trans hy'
  rw [← log_le_iff_le_exp (by positivity),log_pow,log_mul hK.ne' hp.ne']
  rw [← div_le_iff₀ (S_pos hy'),mul_div_assoc,add_div]
  exact hy.le

theorem log_cost (hA : 0 < A) (k : ℕ) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ X : ℝ, 1 ≤ X → X ≤ (exp y)^A →
      (logarithm X)^k ≤ exp (ε*S y) := by
  filter_upwards [power_small (show 0 < 2^21*(A+1) by positivity) k he,eventually_gt_atTop 1]
    with y h hy X hlo hx
  have hh := (log_le_iff_le_exp (by linarith : 0 < 2*X)).mpr (power_range hy hx)
  refine (pow_le_pow_left₀ (log_allowance hlo).pos.le ?_ k).trans h
  rw [logarithm,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end
end
end ConductorCutoffs.Tilted
