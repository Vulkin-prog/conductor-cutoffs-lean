module

public import ConductorCutoffs.ProfileCellCost

/-! # Control of mass, first moment and affinity under cell averaging -/

namespace ConductorCutoffs.Cells
open Real Finset Filter MeasureTheory Primes Profiles
open scoped ENNReal NNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} {P : Classes ι} {ν ξ : Profile ι} {y B ε δ η α θ : ℝ} {m n p : ℕ}
variable {t : Finset Cell} {μ : Measure Ray} [IsFiniteMeasure μ] {b : ℝ}

def part (B b : ℝ) (μ : Measure Ray) :=
  2 * ∫ x in cut B, √(b*g μ x/u x) ∂length

def truncated [Fintype ι] (ν : Profile ι) (b : ι → ℝ) (B : ℝ) :=
  ∑ j, part B (b j) (ν j)

theorem Mesh.mass (h : Mesh B δ t) (μ : Measure Ray) [IsFiniteMeasure μ] :
    ∑ i ∈ t, μ.real i.region ≤ μ.real Set.univ := by
  rw [← measureReal_biUnion_finset h.disjoint (fun i _ ↦ i.meas)]
  exact measureReal_mono (Set.subset_univ _)

theorem Mesh.first (h : Mesh B δ t) (hd : 0 ≤ δ) (hi : Integrable u μ) :
    ∑ i ∈ t, μ.real i.region * i.b ≤ Profiles.moment μ + δ*μ.real Set.univ := by
  have hh : Integrable (fun x ↦ u x + δ) μ := hi.add (integrable_const δ)
  have he : (∫ x, u x + δ ∂μ) = Profiles.moment μ + δ*μ.real Set.univ := by
    rw [integral_add hi (integrable_const _),Profiles.moment,integral_const,smul_eq_mul,mul_comm δ]
  rw [← he]
  refine le_trans ?_ (setIntegral_le_integral (s := cut B) hh
    (ae_of_all _ (fun x ↦ add_nonneg (u_pos x).le hd)))
  rw [h.integral hh]
  refine sum_le_sum fun i hi' ↦ ?_
  rw [← smul_eq_mul,← setIntegral_const]
  exact setIntegral_mono_on (integrable_const _).integrableOn hh.integrableOn i.meas
    fun _ hx ↦ by linarith [h.small i hi',hx.1]

theorem integrable_term (hi : Integrable u μ) (hb : 0 ≤ b) :
    Integrable (fun x ↦ √(b*g μ x/u x)) length := by
  have h := (Affinity.affinity_integrable (weighted_density hi)
    (reference_density hb)).const_mul (1/2:ℝ)
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [show (1/2:ℝ)*(2*√(weighted μ x)*√(reference b x)) =
    √(weighted μ x)*√(reference b x) by ring,← sqrt_mul (weighted_density hi |>.nonneg x)]
  unfold weighted reference
  have := u_pos x
  congr 1
  field_simp

theorem Mesh.gain (h : Mesh B δ t) (hi : Integrable u μ) (hb : 0 < b) :
    part B b μ ≤ ∑ i ∈ t, 2 * √(μ.real i.region * (b*i.width)) := by
  rw [part,h.integral (integrable_term hi hb.le),Finset.mul_sum]
  exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (i.affinity μ hb) (by norm_num)

theorem part_limit (hi : Integrable u μ) (hb : 0 < b) :
    Tendsto (fun B ↦ part B b μ) atTop (𝓝 (term b μ)) := by
  have hm : Monotone cut := fun _ _ h _ hx ↦ lt_of_lt_of_le hx h
  have he : ⋃ B, cut B = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    exact fun x ↦ Set.mem_iUnion.mpr ⟨u x + 1,lt_add_one (u x)⟩
  have h := tendsto_setIntegral_of_monotone cut_meas hm (integrable_term hi hb.le).integrableOn
  rw [he,setIntegral_univ] at h
  exact h.const_mul _

theorem truncated_limit [Fintype ι] (P : Classes ι) (h : InBudget ν) :
    Tendsto (truncated ν P.b) atTop (𝓝 (magnitude P.b ν)) :=
  tendsto_finsetSum _ fun j _ ↦ part_limit (h.1 j) (P.pos j)

end
end
end ConductorCutoffs.Cells
