module

public import ConductorCutoffs.ProfileQuartic

/-! # The mass-constrained entropy and its global expansion -/

namespace ConductorCutoffs.Profiles
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open scoped Topology Asymptotics

/-- Entropy at fixed mass. Only used for masses strictly between zero and one. -/
def envelope (r : ℝ) :=
  sSup {a : ℝ | ∃ ν : Profile Unit, InBudget ν ∧ mass ν = r ∧ magnitude single ν = a}

def gap (r : ℝ) := 2 - 3*(r-1/2)^2 - envelope r

theorem param (t : ℝ) : envelope (h t) = 2*intensity t := (maximal_at_mass t).csSup_eq

theorem symmetry {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) : envelope (1-r) = envelope r := by
  rw [← h_range] at hr
  obtain ⟨t,rfl⟩ := hr
  rw [← h_neg,param,param,intensity_neg]

/-- Global on the open mass interval. Both constants in the first
two inequalities are optimal. -/
theorem quartic {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    81/20*(r-1/2)^4 ≤ gap r ∧ gap r ≤ 20*(r-1/2)^4 ∧
    gap r ≤ 81/20*(r-1/2)^4 + 256/3*(r-1/2)^6 := by
  rw [← h_range] at hr
  obtain ⟨t,rfl⟩ := hr
  rw [gap,param]
  exact error_at_tilt t

theorem expansion :
    (fun r ↦ envelope r - (2-3*(r-1/2)^2-81/20*(r-1/2)^4))
      =O[𝓝 (1/2)] (fun r : ℝ ↦ (r-1/2)^6) := by
  refine Asymptotics.isBigO_iff.mpr ⟨256/3,?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds (show (1/2:ℝ) ∈ Set.Ioo 0 1 by constructor <;> norm_num)]
    with r hr
  obtain ⟨ha,_,hb⟩ := quartic hr
  unfold gap at ha hb
  rw [Real.norm_eq_abs,abs_of_nonpos (by linarith),Real.norm_of_nonneg (by positivity)]
  linarith

theorem quadratic :
    (fun r ↦ envelope r - (2-3*(r-1/2)^2)) =O[𝓝 (1/2)] (fun r : ℝ ↦ (r-1/2)^4) := by
  refine Asymptotics.isBigO_iff.mpr ⟨20,?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds (show (1/2:ℝ) ∈ Set.Ioo 0 1 by constructor <;> norm_num)]
    with r hr
  obtain ⟨ha,hb,_⟩ := quartic hr
  unfold gap at ha hb
  rw [Real.norm_eq_abs,abs_of_nonpos (by linarith [show 0 ≤ (r-1/2)^4 by positivity]),
    Real.norm_of_nonneg (by positivity)]
  linarith

theorem centre_constant :
    Tendsto (fun r ↦ gap r/(r-1/2)^4) (𝓝[≠] (1/2)) (𝓝 (81/20)) := by
  have hf : Tendsto (fun r : ℝ ↦ 81/20+256/3*(r-1/2)^2) (𝓝[≠] (1/2)) (𝓝 (81/20)) := by
    have hc : Continuous (fun r : ℝ ↦ 81/20+256/3*(r-1/2)^2) := by fun_prop
    simpa only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] using
      (hc.tendsto (1/2)).mono_left (nhdsWithin_le_nhds (s := {(1/2 : ℝ)}ᶜ))
  have he : ∀ᶠ r : ℝ in 𝓝[≠] (1/2), 81/20 ≤ gap r/(r-1/2)^4 ∧
      gap r/(r-1/2)^4 ≤ 81/20+256/3*(r-1/2)^2 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds
        (show (1/2:ℝ) ∈ Set.Ioo 0 1 by constructor <;> norm_num))] with r hn hr
    have hne : r-1/2 ≠ 0 := sub_ne_zero.mpr hn
    have hp : 0 < (r-1/2)^4 := by positivity
    rw [le_div_iff₀ hp,div_le_iff₀ hp]
    exact ⟨(quartic hr).1,by linarith [(quartic hr).2.2]⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf (he.mono fun _ hr ↦ hr.1) (he.mono fun _ hr ↦ hr.2)

end
end
end ConductorCutoffs.Profiles
