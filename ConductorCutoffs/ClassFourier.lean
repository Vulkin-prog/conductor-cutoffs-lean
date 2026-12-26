module

public import ConductorCutoffs.Law

/-! # Fourier coefficients with respect to the reduced class -/

namespace ConductorCutoffs.Examples
open Finset PrimeVariance Real
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {q m n : ℕ} [NeZero q]

theorem orthogonal (χ ψ : DC q) :
    ∑ a : (ZMod q)ˣ, conj (χ a.val) * ψ a.val =
      if χ = ψ then (q.totient:ℂ) else 0 := by
  by_cases he : χ = ψ
  · subst ψ
    rw [ite_eq_left rfl]
    have h (a : (ZMod q)ˣ) : conj (χ a.val) * χ a.val = 1 := by
      rw [mul_comm,Complex.mul_conj',χ.unit_norm_eq_one a]
      simp
    simp only [h,sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul,mul_one]
  rw [ite_eq_right he]
  have hu : χ⁻¹ * ψ ≠ 1 := fun h ↦ he (inv_mul_eq_one.mp h)
  obtain ⟨b,hb⟩ := MulChar.ne_one_iff.mp hu
  have ht (a : (ZMod q)ˣ) : conj (χ a.val) * ψ a.val = (χ⁻¹*ψ) a.val := by
    rw [MulChar.mul_apply,MulChar.inv_apply_eq_inv',Complex.inv_eq_conj (χ.unit_norm_eq_one a)]
  simp only [ht]
  refine eq_zero_of_mul_eq_self_left hb ?_
  simpa only [mul_sum,← map_mul,Equiv.coe_mulLeft,Units.val_mul] using
    (Equiv.mulLeft b).bijective.sum_comp (fun a : (ZMod q)ˣ ↦ (χ⁻¹*ψ) a.val)

def rep (a : (ZMod q)ˣ) : ℤ := a.val.val

theorem rep_cast (a : (ZMod q)ˣ) : (rep a : ZMod q) = a.val := by
  simp [rep]

theorem coeff (hm : m.Coprime q) (hn : n.Coprime q) (F D : ℝ) (ψ : DC q) :
    ∑ a : (ZMod q)ˣ, kernel q (rep a) F D m n * ψ a.val =
      (multiplier q F D ψ.conductor:ℂ) * ψ ↑(m*n) := by
  have ht := Nat.totient_pos.mpr (NeZero.pos q)
  have he (a : (ZMod q)ˣ) : IsUnit (rep a : ZMod q) := by rw [rep_cast]; exact a.isUnit
  let B (χ : DC q) := (multiplier q F D χ.conductor:ℂ) * χ ↑(m*n)
  have hs (a : (ZMod q)ˣ) :
      kernel q (rep a) F D m n * ψ a.val =
        (q.totient:ℂ)⁻¹ * ∑ χ : DC q, B χ * (conj (χ a.val) * ψ a.val) := by
    rw [kernel_law (he _) (hm.mul_left hn),mul_assoc,sum_mul]
    refine congrArg (_ * ·) (sum_congr rfl fun χ _ ↦ ?_)
    rw [rep_cast]
    unfold B
    ring
  simp only [hs,← mul_sum]
  rw [sum_comm]
  simp only [← mul_sum,orthogonal,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  unfold B
  field_simp

theorem class_energy (hm : m.Coprime q) (hn : n.Coprime q) (F D : ℝ) :
    (q.totient:ℝ) * ∑ a : (ZMod q)ˣ, ‖kernel q (rep a) F D m n‖^2 =
      ∑ χ : DC q, |multiplier q F D χ.conductor|^2 := by
  rw [← energy_units (fun a : (ZMod q)ˣ ↦ kernel q (rep a) F D m n)]
  refine sum_congr rfl fun χ _ ↦ ?_
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (hm.mul_left hn)
  have hh : ‖χ ↑(m*n)‖ = 1 := χ.unit_norm_eq_one hu.unit
  rw [coeff hm hn,norm_mul,hh,mul_one,Complex.norm_real,Real.norm_eq_abs]

end
end
end ConductorCutoffs.Examples
