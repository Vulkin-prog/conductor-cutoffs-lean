module

public import ConductorCutoffs.ProfileOne

/-! # Strict decrease of h by uniqueness, without differentiating the optimum -/

namespace ConductorCutoffs.Profiles
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

instance : NullSingletonClass length := by
  constructor
  intro x
  rw [length,(MeasurableEmbedding.subtypeVal measurableSet_Ici).comap_apply,Set.image_singleton,
    measure_singleton]

theorem length_ne : length ≠ 0 := by
  intro he
  have H := reference_mass 1
  rw [he,integral_zero_measure] at H
  exact zero_ne_one H

theorem optimal_injective : Function.Injective optimal := by
  intro s t H
  have he : starMeasure 1 (slope 1 s) s = starMeasure 1 (slope 1 t) t := by
    rw [← optimal_eq,← optimal_eq,H]
  have hg := g_star (b := 1) zero_le_one (slope 1 s) s
  rw [he] at hg
  have ha := hg.symm.trans (g_star zero_le_one (slope 1 t) t)
  have heq : ∀ᵐ x ∂length, slope 1 s*u x+s = slope 1 t*u x+t := by
    filter_upwards [ha] with x hx
    simp only [starDensity,one_div,inv_inj] at hx
    exact (sq_eq_sq₀ (tilt_pos (slope_pos one_pos s) (slope_add_pos one_pos s) x).le
      (tilt_pos (slope_pos one_pos t) (slope_add_pos one_pos t) x).le).mp
      (mul_left_cancel₀ (u_pos x).ne' hx)
  let _ := ae_neBot.mpr length_ne
  obtain ⟨x,hx⟩ := heq.exists
  have hne : ∀ᵐ y ∂length, y ≠ x := by
    rw [ae_iff]
    simp
  obtain ⟨y,hy,hxy⟩ := (heq.and hne).exists
  have hd : u y - u x ≠ 0 := sub_ne_zero.mpr (fun he ↦ hxy (Subtype.ext he))
  have hz : (slope 1 t - slope 1 s)*(u y - u x) = 0 := by linarith
  rw [sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hd)] at hx
  linarith

theorem strict_competitor {s t : ℝ} (hne : s ≠ t) :
    magnitude single (optimal s) - t*h s < phi t := by
  refine lt_of_le_of_ne (single_bound (optimal_budget s) t) fun he ↦ ?_
  have H := unique_maximizer single_nn (slope_pos one_pos t) (slope_add_pos one_pos t)
    (by rw [single_sum,slope_eq one_pos]) (optimal s)
  rw [score,ite_eq_left (optimal_budget s),single_sum,EReal.coe_eq_coe_iff] at H
  exact hne (optimal_injective (H.mp he))

theorem h_strictAnti : StrictAnti h := by
  intro s t hst
  have hs := strict_competitor hst.ne
  have ht := strict_competitor hst.ne'
  rw [← single_max t] at hs
  rw [← single_max s] at ht
  exact lt_of_mul_lt_mul_left (show (t-s)*h t < (t-s)*h s by linarith) (sub_nonneg.mpr hst.le)

theorem h_nonneg (t : ℝ) : 0 ≤ h t := by
  rw [h_eq]
  exact integral_nonneg (star_nonneg zero_le_one _ _)

theorem h_pos (t : ℝ) : 0 < h t :=
  lt_of_le_of_lt (h_nonneg (t+1)) (h_strictAnti (lt_add_one _))

theorem intensity_le (t : ℝ) : intensity t ≤ 1 := by
  have H := single_bound (optimal_budget t) 0
  rw [phi_zero,optimal_entropy] at H
  linarith

theorem maximal_at_mass (t : ℝ) :
    IsGreatest {r : ℝ | ∃ ν : Profile Unit, InBudget ν ∧ mass ν = h t ∧
      magnitude single ν = r} (2*intensity t) := by
  refine ⟨⟨optimal t,optimal_budget t,rfl,optimal_entropy t⟩,?_⟩
  rintro _ ⟨ν,hν,hM,rfl⟩
  have H := single_bound hν t
  rw [hM,← single_max,optimal_entropy] at H
  linarith

end
end
end ConductorCutoffs.Profiles
