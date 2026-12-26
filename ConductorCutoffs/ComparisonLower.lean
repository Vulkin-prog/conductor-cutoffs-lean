module

public import ConductorCutoffs.SpikedRow
public import ConductorCutoffs.SmallExample

/-! # The general class lower bound of Theorem 1.1

The statement is given both with an explicit witness on full
rectangles and with the supremum over all admissible data.
-/

namespace ConductorCutoffs
open Finset FreeNumerator FreeNumerator.Conduct Real Examples
open scoped Classical

@[expose] public section
noncomputable section

def lowerConstant := factor/3

theorem lowerConstant_pos : 0 < lowerConstant := div_pos factor_pos (by norm_num)

variable {X M N Q F D : ℝ}

/-- Theorem 1.1, (three), exhibiting one admissible family of coefficients. -/
theorem comparison_witness (b : Parameters X M N Q F D)
    (hm : threshold ≤ M) (hn : threshold ≤ N) (hl : threshold ≤ min F D)
    (hu : max F D ≤ Q) :
    ∃ z : Data, z.Ok M N Q ∧ (full M N).Ok M N Q ∧
      lowerConstant * target X N F D ≤ errorMean X Q F D 2 z (full M N) ^ 2 := by
  let h : Large X M N Q F D := ⟨b,hm,hn,hl,hu⟩
  let A := 1/min F D
  let B := max F D/N
  let C := (max F D)^2/X
  have he : Attains X M N Q F D (max (max A B) C) := by
    rcases max_choice (max A B) C with hh|hh <;> rw [hh]
    · rcases max_choice A B with h'|h' <;> rw [h']
      · exact example_small h
      · exact example_middle h
    · exact example_last h
  obtain ⟨z,hz,hz'⟩ := he
  refine ⟨z,hz,full_ok _ _ _,le_trans ?_ hz'⟩
  have ha : A ≤ max (max A B) C := (le_max_left ..).trans (le_max_left ..)
  have hb : B ≤ max (max A B) C := (le_max_right ..).trans (le_max_left ..)
  have hc : C ≤ max (max A B) C := le_max_right ..
  have hh : (A+B+C)/3 ≤ max (max A B) C := by linarith
  unfold lowerConstant
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hh factor_pos.le

/-- All squared second moments for the original class, at fixed parameters. -/
def values (X M N Q F D : ℝ) : Set ℝ :=
  {v | ∃ (z : Data) (u : Region), z.Ok M N Q ∧ u.Ok M N Q ∧ v = errorMean X Q F D 2 z u ^ 2}

theorem values_bounded (b : Parameters X M N Q F D) :
    BddAbove (values X M N Q F D) := by
  refine ⟨Q * ((logarithm X)^firstLoss 1 * (2 * target X N F D + 1/M)),?_⟩
  rintro _ ⟨z,u,hz,hu,rfl⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (comparison_first (p := 1) le_rfl (by norm_num) b hz hu) b.qp.le)
  let a := sizeAt Q X (discrepancy z u F D)
  have ha (q : ℕ) : 0 ≤ a q := sizeAt_nn b.qp.le b.xp.le _ _
  have hs : ∑ q ∈ box Q, a q ^ 2 ≤ (∑ q ∈ box Q, a q)^2 := by
    rw [sq,sum_mul]
    exact sum_le_sum fun q hq ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (single_le_sum (fun i _ ↦ ha i) hq) (ha _)
  rw [errorMean,moment_sq _ _ _ _ _ b.qp.le b.xp.le,div_self (by norm_num : (2:ℝ) ≠ 0),
    Real.rpow_one,errorMean,moment]
  simp only [one_div,inv_one,Real.rpow_one,Real.rpow_two]
  have hq := b.qp
  field_simp
  exact hs

/-- Theorem 1.1, (three), with one absolute threshold and one positive constant.
The supremum ranges over all coefficients, reduced classes and permitted regions. -/
theorem comparison_lower :
    ∃ Z c : ℝ, 0 < Z ∧ 0 < c ∧ ∀ {X M N Q F D : ℝ}, Parameters X M N Q F D →
      Z ≤ M → Z ≤ N → Z ≤ min F D → max F D ≤ Q →
      c * target X N F D ≤ sSup (values X M N Q F D) := by
  refine ⟨threshold,lowerConstant,threshold_pos,lowerConstant_pos,?_⟩
  intro X M N Q F D b hm hn hl hu
  obtain ⟨z,hz,hv,he⟩ := comparison_witness b hm hn hl hu
  exact he.trans (le_csSup (values_bounded b) ⟨z,_,hz,hv,rfl⟩)

end
end
end ConductorCutoffs
