module

public import ConductorCutoffs.ExamplesForm
public import FreeNumerator.Multiplicative
public import ConductorCutoffs.UniformConstants

/-! # Testing the full rectangle against a lifted character -/

namespace ConductorCutoffs.Examples
open Finset FreeNumerator PrimeVariance Real
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open DirichletCharacter FreeNumerator.Conduct
variable {q r m n : ℕ} {M N : ℝ}

def halfChar (ψ : DC r) (n : ℕ) := conj (ψ n)/2

theorem half_ok (hm : 0 ≤ M) (ψ : DC r) : l2 (box M) (halfChar ψ) ≤ √M := by
  refine sqrt_le_sqrt (le_trans (sum_le_sum
    (g := fun _ ↦ (1/2:ℝ)) (fun m _ ↦ ?_)) ?_)
  · rw [halfChar,norm_div,Complex.norm_conj,Complex.norm_ofNat]
    nlinarith [ψ.norm_le_one m,norm_nonneg (ψ m)]
  · rw [sum_const,nsmul_eq_mul]
    linarith [card_box hm]

variable [NeZero q]

theorem nonunit_right (hn : ¬n.Coprime q) (a : (ZMod q)ˣ) (F D : ℝ) (m : ℕ) :
    kernel q (rep a) F D m n = 0 := by
  have hc : IsUnit (rep a:ZMod q) := by rw [rep_cast]; exact a.isUnit
  have hv : ¬IsUnit ((↑(m*n)):ZMod q) :=
    fun h ↦ hn ((ZMod.isUnit_iff_coprime _ _).mp h).coprime_mul_left
  rw [kernel,cond_high hc,denKernel,ite_eq_right hn]
  simp only [unitTerm,fun χ : DC q ↦ χ.map_nonunit hv,mul_zero,sum_const_zero,zero_div,sub_zero]

theorem single_coeff (hr : r ∣ q) (ψ : DC r) (F D : ℝ) (m n : ℕ) :
    let χ := changeLevel hr ψ
    (halfChar ψ n * halfChar χ m) *
      (∑ a : (ZMod q)ˣ, kernel q (rep a) F D m n * χ a.val) =
        if n.Coprime q then (if m.Coprime q then (multiplier q F D χ.conductor:ℂ)/4 else 0)
        else 0 := by
  intro χ
  by_cases hn : n.Coprime q
  · rw [ite_eq_left hn]
    by_cases hm : m.Coprime q
    · rw [ite_eq_left hm,coeff hm hn,Nat.cast_mul,map_mul]
      have hv : χ n = ψ n := (lifted hr ψ n).trans (ite_eq_left hn)
      have ht (x : ℕ) (hx : x.Coprime q) : conj (χ x) * χ x = 1 := by
        have hu := (ZMod.isUnit_iff_coprime _ _).mpr hx
        have hh : ‖χ x‖ = 1 := χ.unit_norm_eq_one hu.unit
        rw [mul_comm,Complex.mul_conj',hh]
        simp
      unfold halfChar
      rw [← hv]
      calc
        _ = (multiplier q F D χ.conductor:ℂ)/4 * (conj (χ m) * χ m) * (conj (χ n) * χ n) := by ring
        _ = _ := by rw [ht m hm,ht n hn,mul_one,mul_one]
    · have he : χ m = 0 := MulChar.map_nonunit _ fun h ↦ hm ((ZMod.isUnit_iff_coprime ..).mp h)
      simp [hm,halfChar,he]
  · simp only [nonunit_right hn,zero_mul,sum_const_zero,mul_zero,ite_eq_right hn]

theorem form_coeff (hr : r ∣ q) (ψ : DC r) (M N F D : ℝ) :
    let χ := changeLevel hr ψ
    ∑ a : (ZMod q)ˣ, form M N F D q a.val.val (halfChar χ) (halfChar ψ) * χ a.val =
      ((copSet N q).card:ℂ) * ((copSet M q).card:ℂ) * (multiplier q F D χ.conductor:ℂ) / 4 := by
  intro χ
  have hs (a : (ZMod q)ˣ) :
      form M N F D q a.val.val (halfChar χ) (halfChar ψ) * χ a.val =
      ∑ n ∈ box N, ∑ m ∈ box M, (halfChar ψ n * halfChar χ m) *
        (kernel q (rep a) F D m n * χ a.val) := by
    simp only [rep,form,mul_sum,sum_mul,mul_assoc]
  simp only [hs]
  rw [sum_comm]
  have ht (n : ℕ) :
      ∑ a : (ZMod q)ˣ, ∑ m ∈ box M, (halfChar ψ n * halfChar χ m) *
        (kernel q (rep a) F D m n * χ a.val) =
      if n.Coprime q then ((copSet M q).card:ℂ) * ((multiplier q F D χ.conductor:ℂ) /4) else 0 := by
    rw [sum_comm]
    have hh := fun m ↦ single_coeff hr ψ F D m n
    change ∀ m : ℕ, (halfChar ψ n * halfChar χ m) *
      (∑ a : (ZMod q)ˣ, kernel q (rep a) F D m n * χ a.val) = _ at hh
    simp only [← mul_sum,hh]
    split_ifs
    · rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
    · exact sum_const_zero
  simp only [ht]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  unfold copSet
  ring

end
end
end ConductorCutoffs.Examples
