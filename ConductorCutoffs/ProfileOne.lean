module

public import ConductorCutoffs.ProfileScale

/-! # The one-class mass h and its entropy for all tilts -/

namespace ConductorCutoffs.Profiles
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

def single : Unit → ℝ := fun _ ↦ 1

theorem single_nn : ∀ j, 0 ≤ single j := fun _ ↦ zero_le_one

theorem single_sum : ∑ j, single j = 1 := by simp [single]

def optimal (t : ℝ) : Profile Unit :=
  star single_nn (slope_pos one_pos t) (slope_add_pos one_pos t)

def h (t : ℝ) := mass (optimal t)

def intensity (t : ℝ) := price 1 (slope 1 t) (fun _ ↦ t)

theorem optimal_eq (t : ℝ) :
    (optimal t () : Measure Ray) = starMeasure 1 (slope 1 t) t := rfl

theorem optimal_budget (t : ℝ) : InBudget (optimal t) :=
  star_budget single_nn (slope_pos one_pos t) (slope_add_pos one_pos t)
    (by rw [single_sum,slope_eq one_pos])

theorem optimal_first (t : ℝ) : first (optimal t) = 1 :=
  star_total single_nn (slope_pos one_pos t) (slope_add_pos one_pos t)
    (by rw [single_sum,slope_eq one_pos])

theorem h_eq (t : ℝ) : h t = ∫ x, starDensity 1 (slope 1 t) t x ∂length := by
  have he : h t = (optimal t () : Measure Ray).real Set.univ := by simp [h,mass]
  have hi := integral_const (μ := (optimal t () : Measure Ray)) (1:ℝ)
  rw [smul_eq_mul,mul_one] at hi
  rw [he,← hi,optimal_eq,starMeasure,integral_withDensity_eq_integral_toReal_smul
    (star_meas ..).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul,mul_one,fun x ↦ ENNReal.toReal_ofReal (star_nonneg (show (0:ℝ) ≤ 1 from zero_le_one) (slope 1 t) t x)]

theorem h_zero : h 0 = 1/2 := by
  rw [h_eq,slope_zero one_pos,Real.sqrt_one]
  have he (x : Ray) : starDensity 1 1 0 x = u x ^ (-3:ℝ) := by
    rw [starDensity,one_mul,add_zero,one_div,Real.rpow_neg (u_pos x).le]
    rw [show (3:ℝ) = ((3:ℕ) : ℝ) by norm_num,Real.rpow_natCast]
    ring
  simp only [he,length,u]
  rw [integral_subtype_comap measurableSet_Ici (fun a : ℝ ↦ a ^ (-3:ℝ)),
    integral_Ici_eq_integral_Ioi,integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
  norm_num

theorem intensity_eq (t : ℝ) : intensity t = slope 1 t + t*h t := by
  let μ : Measure Ray := optimal t ()
  let z := slope 1 t
  have hz : 0 < z := slope_pos one_pos t
  have ht : 0 < z+t := slope_add_pos one_pos t
  have he : moment μ = 1 := by simpa only [first,Fintype.sum_unique] using optimal_first t
  have hm : μ.real Set.univ = h t := by simp [μ,h,mass]
  have hs : μ.singularPart length = 0 := singularPart_star 1 z t
  have hi : Integrable u μ := (optimal_budget t).1 ()
  have H := tilt_decomposition hi z t
  rw [he,hm,hs,integral_zero_measure,add_zero,mul_one] at H
  rw [intensity,← kernel_price,← H]
  apply integral_congr_ae
  filter_upwards [g_star zero_le_one z t] with x hx
  change g μ x = starDensity 1 z t x at hx
  have hp := tilt_pos hz ht x
  have := u_pos x
  change kernel 1 z t x = tiltMass z t x * g μ x
  rw [hx,starDensity,kernel,tiltMass]
  field_simp

theorem single_max (t : ℝ) :
    magnitude single (optimal t) - t * h t = phi t := by
  have H := score_star single_nn (slope_pos one_pos t) (slope_add_pos one_pos t)
    (by rw [single_sum,slope_eq one_pos])
  rw [single_sum] at H
  change score single t (optimal t) = (phi t : EReal) at H
  rwa [score,ite_eq_left (optimal_budget t),EReal.coe_eq_coe_iff] at H

theorem optimal_entropy (t : ℝ) : magnitude single (optimal t) = 2*intensity t := by
  have H := single_max t
  change magnitude single (optimal t) - t*h t = slope 1 t + intensity t at H
  linarith [intensity_eq t]

theorem single_bound {ν : Profile Unit} (hi : InBudget ν) (t : ℝ) :
    magnitude single ν - t*mass ν ≤ phi t := by
  have H := score_le single_nn (slope_pos one_pos t) (slope_add_pos one_pos t) ν
  rwa [score,ite_eq_left hi,EReal.coe_le_coe_iff,single_sum] at H

end
end
end ConductorCutoffs.Profiles
