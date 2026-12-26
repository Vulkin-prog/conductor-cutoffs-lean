module

public import ConductorCutoffs.ProfileWeight

/-! # Continuous dual objectives on tuples of weak measures -/

namespace ConductorCutoffs.Profiles
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Affinity

variable {ι : Type*} [Fintype ι]

/-- At fixed limiting slope, every component can be optimized separately. -/
theorem one_approx {μ : Measure Ray} [IsFiniteMeasure μ] {z b η : ℝ}
    (h : Integrable u μ) (hb : 0 ≤ b) (hz : 0 < z) (hη : 0 < η) :
    ∃ W : Weight z, z * moment μ + price b z W.w + (∫ x, W.w x ∂μ) ≤ term b μ + η := by
  let _ := singular_finite h
  obtain ⟨t,hc,hk,ht,hcost⟩ := approximate (singular_singular μ)
    (weighted_density h) (reference_density hb) hz hη
  refine ⟨toWeight z hc hk ht,?_⟩
  rw [← cost_eq h,toWeight_normal,← affinity_eq]
  exact hcost

theorem one_bound {μ : Measure Ray} [IsFiniteMeasure μ] {z b : ℝ}
    (h : Integrable u μ) (hb : 0 ≤ b) (W : Weight z) :
    term b μ ≤ z * moment μ + price b z W.w + ∫ x, W.w x ∂μ := by
  obtain ⟨e,he,hW⟩ := W.normal_bounds
  rw [← cost_eq h,← affinity_eq]
  exact cost_ge _ (weighted_density h) (reference_density hb) hW he

def magnitude (b : ι → ℝ) (ν : Profile ι) := ∑ j, term (b j) (ν j)

/-- One common slope and independent compact perturbations. -/
structure Trial (ι : Type*) where
  z : ℝ
  pos : 0 < z
  tests : ι → Weight z

def I (b : ι → ℝ) (W : Trial ι) := ∑ j, price (b j) W.z (W.tests j).w

def pairing (ν : Profile ι) (W : Trial ι) := ∑ j, ∫ x, (W.tests j).w x ∂(ν j : Measure Ray)

def objective (b : ι → ℝ) (ν : Profile ι) (W : Trial ι) := W.z + I b W + pairing ν W

theorem pairing_continuous (W : Trial ι) : Continuous (fun ν : Profile ι ↦ pairing ν W) :=
  continuous_finsetSum _ fun j _ ↦
    (compact_test (W.tests j).cont (W.tests j).compact).comp (continuous_apply j)

theorem objective_continuous (b : ι → ℝ) (W : Trial ι) :
    Continuous (fun ν ↦ objective b ν W) :=
  continuous_const.add (pairing_continuous W)

variable {ν : Profile ι} {b : ι → ℝ}

theorem objective_ge (hb : ∀ j, 0 ≤ b j) (h : InBudget ν) (W : Trial ι) :
    magnitude b ν ≤ objective b ν W := by
  have H := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
    one_bound (μ := ν j) (h.1 j) (hb j) (W.tests j)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at H
  have h1 := mul_le_mul_of_nonneg_left h.2 W.pos.le
  rw [mul_one] at h1
  exact H.trans (add_le_add_left (add_le_add_left h1 _) _)

theorem objective_approx (hb : ∀ j, 0 ≤ b j) (h : InBudget ν)
    {ε : ℝ} (hε : 0 < ε) : ∃ W : Trial ι, objective b ν W ≤ magnitude b ν + ε := by
  let z := ε/2
  have hz : 0 < z := by unfold z; positivity
  let η := z/((Fintype.card ι : ℝ)+1)
  have he : 0 < η := by unfold η; positivity
  choose T hT using fun j ↦ one_approx (μ := ν j) (h.1 j) (hb j) hz he
  let W : Trial ι := ⟨z,hz,T⟩
  have H := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hT j)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
  change z * first ν + I b W + pairing ν W ≤ magnitude b ν + Fintype.card ι * η at H
  have hm : 0 ≤ first ν := Finset.sum_nonneg fun j _ ↦ integral_nonneg fun x ↦ (u_pos x).le
  have hu : η * ((Fintype.card ι : ℝ)+1) = z := div_mul_cancel₀ _ (by positivity)
  have hz' : z+z = ε := by unfold z; ring
  refine ⟨W,?_⟩
  change z + I b W + pairing ν W ≤ magnitude b ν + ε
  linarith [mul_nonneg hz.le hm]

end
end
end ConductorCutoffs.Profiles
