module

public import ConductorCutoffs.CutTest
public import ConductorCutoffs.ProfileMonotone

/-! # The two truncated integrals at zero tilt -/

namespace ConductorCutoffs.Concentration
open Real Finset Filter Primes Profiles
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι α : Type*} {l : Filter α} {Y X W F G : α → ℝ} {ν : Profile ι}
    {K : Set (Profile ι)} {m : α → Set (Profile ι) → ℝ}
    {r t y c U V p a : ℝ} {b : ι → ℝ}
open MeasureTheory
open scoped ENNReal
variable {B D : ℝ} {μ : Measure Ray} {f : Ray → ℝ} {n : ℕ} {x : Ray}

theorem power_integral (hB : 1 ≤ B) (ha : a ≠ -1) :
    (∫ x, partialSum B (fun v ↦ u v ^ a) x ∂length) =
      (B^(a+1) - 1) / (a+1) := by
  let g : ℝ → ℝ := (Set.Iic B).indicator (fun z ↦ z^a)
  have he : partialSum B (fun v ↦ u v ^ a) = fun v : Ray ↦ g v := by
    funext v
    by_cases h : (v:ℝ) ≤ B <;> simp [partialSum,g,u,h]
  rw [he,length,integral_subtype_comap measurableSet_Ici g]
  unfold g
  rw [setIntegral_indicator measurableSet_Iic,Set.Ici_inter_Iic,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hB,
    integral_rpow (Or.inr ⟨ha,by simp [Set.uIcc_of_le hB]⟩),one_rpow]

theorem cut_formula (hp : 0 ≤ c) (hB : 1 ≤ B) (ha : a ≠ -1)
    (he : ∀ x, starDensity c V 0 x * f x = (c/V^2)*u x ^ a) :
    (∫ x, partialSum B f x ∂starMeasure c V 0) = (c/V^2)*((B^(a+1)-1)/(a+1)) := by
  have hm := (star_meas c V 0).ennreal_ofReal
  have hs : ∀ᵐ x ∂length, ENNReal.ofReal (starDensity c V 0 x) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [starMeasure,integral_withDensity_eq_integral_toReal_smul hm hs,
    ← power_integral hB ha,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul,ENNReal.toReal_ofReal (star_nonneg hp V 0 x)]
  by_cases hx : u x ≤ B <;> simp [partialSum,hx,he]

theorem cut_count (hp : 0 ≤ c) (hz : 0 < V) (hB : 1 ≤ B) :
    (∫ x, partialSum B (fun _ ↦ 1) x ∂starMeasure c V 0) =
      (c/V^2)*((1-1/B^2)/2) := by
  have h : ∀ x, starDensity c V 0 x * 1 = (c/V^2)*u x ^ (-3:ℝ) := by
    intro x
    have hu := u_pos x
    rw [starDensity,Real.rpow_neg hu.le,show u x^(3:ℝ)=u x^3 by norm_cast]
    field_simp
    ring
  rw [cut_formula hp hB (by norm_num : (-3:ℝ) ≠ -1) h,
    show (-3:ℝ)+1 = -2 by norm_num,rpow_neg (zero_le_one.trans hB),rpow_two]
  ring

theorem cut_first (hp : 0 ≤ c) (hz : 0 < V) (hB : 1 ≤ B) :
    (∫ x, partialSum B u x ∂starMeasure c V 0) = (c/V^2)*(1-1/B) := by
  have h : ∀ x, starDensity c V 0 x * u x = (c/V^2)*u x ^ (-2:ℝ) := by
    intro x
    have hu := u_pos x
    rw [star_mul,Real.rpow_neg hu.le,rpow_two]
    field_simp
    ring
  rw [cut_formula hp hB (by norm_num : (-2:ℝ) ≠ -1) h,
    show (-2:ℝ)+1 = -1 by norm_num,rpow_neg (zero_le_one.trans hB),rpow_one]
  ring

variable [Fintype ι] [Nonempty ι]

theorem optimum_ae (P : Classes ι) (t : ℝ) (j : ι) (hB : 1 ≤ B) :
    ∀ᵐ x ∂(optimum P t j : Measure Ray), u x ≠ B := by
  rw [optimum,star_eq,starMeasure]
  rw [ae_iff]
  apply withDensity_absolutelyContinuous
  rw [← ae_iff]
  filter_upwards [length.ae_ne ⟨B,hB⟩] with x hx
  exact fun h ↦ hx (Subtype.ext h)

theorem optimum_int (P : Classes ι) (t : ℝ) (j : ι) :
    Integrable u (optimum P t j : Measure Ray) :=
  (star_first (P.pos j).le (slope_pos (total_pos P) t) (slope_add_pos (total_pos P) t)).1

def share (P : Classes ι) (j : ι) := P.b j / (∑ i, P.b i)

theorem optimal_count (P : Classes ι) (j : ι) (hB : 1 ≤ B) :
    statistic B (fun _ ↦ 1) j (optimum P 0) = share P j * ((1-1/B^2)/2) := by
  rw [statistic,optimum,star_eq,cut_count (P.pos j).le (slope_pos (total_pos P) 0) hB,
    slope_zero (total_pos P),sq_sqrt (total_pos P).le,share]

theorem optimal_logged (P : Classes ι) (j : ι) (hB : 1 ≤ B) :
    statistic B u j (optimum P 0) = share P j * (1-1/B) := by
  rw [statistic,optimum,star_eq,cut_first (P.pos j).le (slope_pos (total_pos P) 0) hB,
    slope_zero (total_pos P),sq_sqrt (total_pos P).le,share]

end
end
end ConductorCutoffs.Concentration
