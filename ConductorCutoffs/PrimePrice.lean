module

public import ConductorCutoffs.PrimeMoving
public import ConductorCutoffs.ProfileTrial

/-! # The cost integral as a limit of prime sums, with no tail regularity assumption -/

namespace ConductorCutoffs.Primes
open MeasureTheory Real Filter Finset
open scoped ENNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Profiles

def ray (x : ℝ) : Ray := ⟨max 1 x,le_max_left ..⟩

theorem ray_val (x : Ray) : ray (u x) = x := Subtype.ext (max_eq_right (u_ge x))

theorem ray_cont : Continuous ray :=
  (continuous_const.max continuous_id).subtype_mk _

def inverse {z : ℝ} (W : Profiles.Weight z) (x : ℝ) :=
  1 / (z * u (ray x) + W.w (ray x))

variable {z b : ℝ} {P : Set ℕ}

theorem inverse_pos (W : Profiles.Weight z) (x : ℝ) : 0 < inverse W x :=
  one_div_pos.mpr (W.pos _)

theorem inverse_cont (W : Profiles.Weight z) : Continuous (inverse W) :=
  continuous_const.div ((continuous_const.mul (u_cont.comp ray_cont)).add
    (W.cont.comp ray_cont)) (fun _ ↦ (W.pos _).ne')

theorem inverse_upper (W : Profiles.Weight z) :
    ∃ D : ℝ, 0 < D ∧ ∀ x, 1 ≤ x → inverse W x ≤ D/x := by
  obtain ⟨e,he,h⟩ := W.normal_bounds
  refine ⟨1/e,by positivity,fun x hx ↦ ?_⟩
  have hm := mul_le_mul_of_nonneg_left (h.low (ray x)) (u_pos (ray x)).le
  rw [W.normal_eq] at hm
  have hv : u (ray x) = x := max_eq_right hx
  rw [inverse,div_div,mul_comm e]
  refine one_div_le_one_div_of_le (mul_pos (zero_lt_one.trans_le hx) he) ?_
  exact le_trans (le_of_eq (congrArg (· * e) hv.symm)) hm

theorem inverse_value (W : Profiles.Weight z) (x : Ray) :
    inverse W (u x) / u x = 1/(u x*(z*u x+W.w x)) := by
  rw [inverse,ray_val,div_div,mul_comm]

theorem inverse_integrable (W : Profiles.Weight z) :
    IntegrableOn (fun x ↦ inverse W x / x) (Set.Ici 1) := by
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ici]
  change Integrable (fun x ↦ inverse W (u x)/u x) length
  simp only [inverse_value]
  exact price_integrable W

theorem price_limit (b : ℝ) (W : Profiles.Weight z) :
    Tendsto (fun A ↦ b*area 1 A (inverse W)) atTop (𝓝 (price b z W.w)) := by
  have he : (∫ x in Set.Ici 1, inverse W x/x) =
      ∫ x, 1/(u x*(z*u x+W.w x)) ∂length := by
    rw [← integral_subtype_comap measurableSet_Ici (fun a : ℝ ↦ inverse W a/a)]
    exact integral_congr_ae (ae_of_all _ (inverse_value W))
  rw [price,← he]
  exact area_limit _ (inverse_integrable W)

theorem Density.price_upper (hp : Density P b) (hb : 0 ≤ b) (W : Profiles.Weight z)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ B, sample P y 1 B (inverse W) ≤ price b z W.w + ε := by
  obtain ⟨D,hD,hg⟩ := inverse_upper W
  obtain ⟨_,_,h⟩ := hp.moving_estimate hb (fun x _ ↦ (inverse_pos W x).le)
    hg hD.le (inverse_cont W).continuousOn (price_limit b W) he
  exact h.mono fun _ hy ↦ hy.1

theorem Density.price_convergence {α : Type*} {l : Filter α} {Y U : α → ℝ}
    (hp : Density P b) (hb : 0 ≤ b) (W : Profiles.Weight z)
    (hy : Tendsto Y l atTop) (hu : Tendsto U l atTop) :
    Tendsto (fun i ↦ sample P (Y i) 1 (U i) (inverse W)) l (𝓝 (price b z W.w)) := by
  obtain ⟨D,hD,hg⟩ := inverse_upper W
  exact hp.moving_limit hb (fun x _ ↦ (inverse_pos W x).le) hg hD.le
    (inverse_cont W).continuousOn (price_limit b W) hy hu

/-- Equation (int-primes), with any endpoint whose logarithm divided
by log y tends to infinity. -/
theorem cost_convergence {ι α : Type*} [Fintype ι] {l : Filter α} {Y U : α → ℝ}
    (P : Classes ι) (W : Trial ι) (hy : Tendsto Y l atTop) (hu : Tendsto U l atTop) :
    Tendsto (fun i ↦ ∑ j, sample (P.primes j) (Y i) 1 (U i) (inverse (W.tests j))) l
      (𝓝 (I P.b W)) :=
  tendsto_finsetSum _ fun j _ ↦ (P.density j).price_convergence (P.pos j).le _ hy hu

end
end
end ConductorCutoffs.Primes
