module

public import ConductorCutoffs.ProfileMeshBounds

/-! # Uniform approximation of finitely many weak coordinates on a mesh -/

namespace ConductorCutoffs.Cells
open Real Finset Filter MeasureTheory Primes Profiles
open scoped ENNReal NNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} {P : Classes ι} {ν ξ : Profile ι} {y B ε δ η α θ : ℝ} {m n p : ℕ}
variable {t : Finset Cell} {μ : Measure Ray} [IsFiniteMeasure μ] {b : ℝ}

def Probe.simple (c : Probe ι) (ν : Profile ι) (t : Finset Cell) :=
  ∑ i ∈ t, (ν c.j : Measure Ray).real i.region * c.f i.left

def Gentle (t : Finset Cell) (L : Finset (Probe ι)) (ε : ℝ) :=
  ∀ c ∈ L, ∀ i ∈ t, ∀ x : Ray, i.a ≤ u x → u x ≤ i.b → |c.f x - c.f i.left| ≤ ε

theorem gentle_mesh (hB : 1 ≤ B) (hd : 0 < δ) (L : Finset (Probe ι)) (he : 0 < ε) :
    ∃ t, Mesh B δ t ∧ Gentle t L ε := by
  have hh (c : Probe ι) : ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∀ a ∈ Set.Icc (1:ℝ) B, ∀ x ∈ Set.Icc (1:ℝ) B, |x-a| ≤ r →
        |c.f (ray x)-c.f (ray a)| ≤ ε := by
    obtain ⟨d,h₀,H⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := (1:ℝ)) (b := B)).uniformContinuousOn_of_continuous
        (c.f.continuous.comp ray_cont).continuousOn) ε he
    filter_upwards [(gt_mem_nhds h₀).filter_mono nhdsWithin_le_nhds] with r hr a ha x hx h
    simpa [Real.dist_eq] using (H x hx a ha (by rw [Real.dist_eq]; exact h.trans_lt hr)).le
  obtain ⟨r,⟨hr,hl⟩,hp⟩ := (((eventually_all_finset L).mpr (fun c _ ↦ hh c)).and
    ((gt_mem_nhds hd).filter_mono nhdsWithin_le_nhds) |>.and self_mem_nhdsWithin).exists
  obtain ⟨t,ht⟩ := mesh_exists hB (show 0 < r from hp)
  refine ⟨t,⟨ht.high,fun i hi ↦ (ht.small i hi).trans hl.le,ht.sep,ht.cover⟩,?_⟩
  intro c hc i hi x ha hb
  have hg := ht.high i hi
  have H := hr c hc (u i.left) ⟨i.one,i.strict.le.trans hg⟩ (u x) ⟨u_ge x,hb.trans hg⟩
  rw [ray_val,ray_val] at H
  refine H ?_
  rw [abs_of_nonneg (sub_nonneg.mpr (show u i.left ≤ u x from ha))]
  exact (sub_le_sub hb (le_refl i.a)).trans (ht.small i hi)

theorem tail (hi : Integrable u μ) (hb : 0 < B) :
    μ.real (cut B)ᶜ ≤ Profiles.moment μ / B := by
  rw [le_div_iff₀ hb,mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hb.le)
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x ↦ (u_pos x).le) hi B)
  exact measureReal_mono (fun x hx ↦ show B ≤ u x from le_of_not_gt (show ¬ u x < B from hx))

theorem Probe.simple_error (c : Probe ι) {L : Finset (Probe ι)}
    (ht : Mesh B δ t) (h : Gentle t L ε) (hc : c ∈ L)
    (he : 0 ≤ ε) (hb : 0 < B) (hi : Integrable u (ν c.j : Measure Ray)) :
    |c.eval ν - c.simple ν t| ≤ ε*(ν c.j : Measure Ray).real Set.univ +
      Profiles.moment (ν c.j)/B := by
  let μ : Measure Ray := ν c.j
  have hf := c.f.integrable μ
  have hh : |∫ x in (cut B)ᶜ, c.f x ∂μ| ≤ Profiles.moment μ/B := by
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := 1) (measure_lt_top _ _) ?_).trans ?_
    · exact fun x _ ↦ by rw [Real.norm_eq_abs]; exact c.bound x
    rw [one_mul]
    exact tail hi hb
  unfold eval simple
  change |(∫ x, c.f x ∂μ)-_| ≤ _
  rw [← integral_add_compl (cut_meas B) hf,add_sub_right_comm,ht.integral hf,← sum_sub_distrib]
  refine (abs_add_le ..).trans (add_le_add ?_ hh)
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ht.mass μ) he)
  rw [Finset.mul_sum]
  refine sum_le_sum fun i hi' ↦ ?_
  change |(∫ x in i.region, c.f x ∂μ) - μ.real i.region * c.f i.left| ≤ _
  rw [← smul_eq_mul,← setIntegral_const,← integral_sub hf.integrableOn
    (integrable_const _).integrableOn,← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
    fun x hx ↦ by rw [Real.norm_eq_abs]; exact h c hc i hi' x hx.1 hx.2.le

end
end
end ConductorCutoffs.Cells
