module

public import ConductorCutoffs.ProfileEquality
public import ConductorCutoffs.ProfileDual

/-! # Exact deficit and unique maximizer for the tilted variational problem -/

namespace ConductorCutoffs.Profiles
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {b : ι → ℝ} {ν : Profile ι} {z t : ℝ}

def mass (ν : Profile ι) := ∑ j, (ν j : Measure Ray).real Set.univ

def peak (B z t : ℝ) := z + price B z (fun _ ↦ t)

def score (b : ι → ℝ) (t : ℝ) (ν : Profile ι) : EReal :=
  if InBudget ν then ((magnitude b ν - t*mass ν : ℝ) : EReal) else ⊥

theorem mass_continuous : Continuous (mass (ι := ι)) := by
  have he (μ : FiniteMeasure Ray) : (μ : Measure Ray).real Set.univ = (μ.mass : ℝ) := by
    rw [measureReal_def,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]
  simp only [show mass (ι := ι) = fun ν ↦ ∑ j, ((ν j).mass : ℝ) by
    funext ν; simp only [mass,he]]
  exact continuous_finsetSum _ fun j _ ↦
    NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp (continuous_apply j))

theorem score_eq (b : ι → ℝ) (t : ℝ) (ν : Profile ι) :
    score b t ν = entropy b ν - ↑(t*mass ν) := by
  by_cases h : InBudget ν
  · rw [score,entropy,ite_eq_left h,ite_eq_left h,EReal.coe_sub]
  · simp [score,entropy,h]

/-- Equation (deficit). Both the unused budget and the singular masses
are paid in addition to the nonnegative square integrals. -/
theorem deficit (hb : ∀ j, 0 ≤ b j) (hz : 0 < z) (ht : 0 < z+t) (h : InBudget ν) :
    peak (∑ j, b j) z t - (magnitude b ν - t*mass ν) =
    z*(1-first ν) + ∑ j, defect (b j) z t (ν j) := by
  simp only [fun j ↦ defect_formula (h.1 j) (hb j) hz ht,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum,price,← Finset.sum_mul,peak,magnitude,first,mass]
  ring

theorem score_le (hb : ∀ j, 0 ≤ b j) (hz : 0 < z) (ht : 0 < z+t) (ν : Profile ι) :
    score b t ν ≤ (peak (∑ j, b j) z t : EReal) := by
  by_cases h : InBudget ν
  · rw [score,ite_eq_left h,EReal.coe_le_coe_iff,← sub_nonneg,deficit hb hz ht h]
    exact add_nonneg (mul_nonneg hz.le (sub_nonneg.mpr h.2))
      (Finset.sum_nonneg fun _ _ ↦ defect_nonneg _ hz ht _)
  · rw [score,ite_eq_right h]
    exact bot_le

theorem score_star (hb : ∀ j, 0 ≤ b j) (hz : 0 < z) (ht : 0 < z+t)
    (he : z*(z+t) = ∑ j, b j) :
    score b t (star hb hz ht) = (peak (∑ j, b j) z t : EReal) := by
  have hi := star_budget hb hz ht he
  have H := deficit hb hz ht hi
  simp only [star_total hb hz ht he,sub_self,mul_zero,star_eq,fun j ↦ defect_star (hb j) hz ht,
    Finset.sum_const_zero,add_zero] at H
  rw [score,ite_eq_left hi,sub_eq_zero.mp H]

theorem unique_maximizer (hb : ∀ j, 0 ≤ b j) (hz : 0 < z) (ht : 0 < z+t)
    (he : z*(z+t) = ∑ j, b j) (ν : Profile ι) :
    score b t ν = (peak (∑ j, b j) z t : EReal) ↔ ν = star hb hz ht := by
  refine ⟨fun H ↦ ?_,fun H ↦ H.symm ▸ score_star hb hz ht he⟩
  have hi : InBudget ν := by
    by_contra hn
    rw [score,ite_eq_right hn] at H
    exact EReal.coe_ne_bot _ H.symm
  rw [score,ite_eq_left hi,EReal.coe_eq_coe_iff] at H
  have hd := deficit hb hz ht hi
  rw [H,sub_self] at hd
  have hp (j : ι) (_ : j ∈ Finset.univ) : 0 ≤ defect (b j) z t (ν j) :=
    defect_nonneg _ hz ht _
  have hs := (add_eq_zero_iff_of_nonneg (mul_nonneg hz.le (sub_nonneg.mpr hi.2))
    (Finset.sum_nonneg hp)).mp hd.symm
  funext j
  apply FiniteMeasure.toMeasure_injective
  exact eq_star_of_defect_zero (hi.1 j) (hb j) hz ht
    ((Finset.sum_eq_zero_iff_of_nonneg hp).mp hs.2 j (Finset.mem_univ _))

end
end
end ConductorCutoffs.Profiles
