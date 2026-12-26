module

public import ConductorCutoffs.ShiftedPower
import Mathlib.Tactic.Ring

/-! # A finite set of roots and an affine change of variable

An affine map of positive real slope which preserves two distinct
roots and all their forward iterates inside a finite root set has
slope one. This argument also treats roots off the real axis.
-/

namespace ConductorCutoffs
open Polynomial

@[expose] public section
noncomputable section

def TwoRoots (p : ℂ[X]) : Prop :=
  ∃ x y : ℂ, x ≠ y ∧ p.IsRoot x ∧ p.IsRoot y

theorem affine_roots_slope {p : ℂ[X]} (h0 : p ≠ 0) (h2 : TwoRoots p)
    {v : ℝ} (hv : 0 < v) {b : ℂ}
    (h : ∀ z : ℂ, p.IsRoot z → p.IsRoot (v * z + b)) : v = 1 := by
  obtain ⟨x, y, hxy, hx, hy⟩ := h2
  let f (z : ℂ) := v * z + b
  have hr (z : ℂ) (hz : p.IsRoot z) (n : ℕ) : f^[n] z ∈ p.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots h0]
    induction n with
    | zero => exact hz
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact h _ ih
  have hdiff (n : ℕ) : f^[n] x - f^[n] y = ((v^n : ℝ) : ℂ) * (x-y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ,
        Complex.ofReal_mul]
      change (v : ℂ) * f^[n] x + b - ((v : ℂ) * f^[n] y + b) = _
      rw [add_sub_add_right_eq_sub, ← mul_sub, ih]
      ring
  let g (n : ℕ) : (↥p.roots.toFinset) × (↥p.roots.toFinset) :=
    (⟨f^[n] x, hr x hx n⟩, ⟨f^[n] y, hr y hy n⟩)
  obtain ⟨n, m, hnm, he⟩ := Finite.exists_ne_map_eq_of_infinite g
  have hpow : v^n = v^m := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
    rw [← hdiff, ← hdiff]
    exact congrArg (fun z ↦ z.1.val - z.2.val) he
  rcases lt_trichotomy v 1 with hlt | heq | hgt
  · exact (hnm ((pow_right_strictAnti₀ hv hlt).injective hpow)).elim
  · exact heq
  · exact (hnm ((pow_right_strictMono₀ hgt).injective hpow)).elim

def linePoly (p : ℝ[X]) (v b w : ℝ) := p.comp (C v * X + C b) - C w * p

theorem line_degree (p : ℝ[X]) (v b w : ℝ) :
    (linePoly p v b w).natDegree ≤ p.natDegree := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ (natDegree_C_mul_le _ _))
  rw [natDegree_comp, natDegree_add_C]
  exact (Nat.mul_le_mul_left _ (natDegree_C_mul_le _ _)).trans (by simp)

theorem line_nonzero {p : ℝ[X]} (hp : 0 < p.leadingCoeff)
    (h2 : TwoRoots (p.map Complex.ofRealHom)) {v b w : ℝ}
    (hv : 0 < v) (hw : w ≠ 1) : linePoly p v b w ≠ 0 := by
  intro he
  have hy := sub_eq_zero.mp he
  have hp0 : p ≠ 0 := leadingCoeff_ne_zero.mp hp.ne'
  have hc := (Polynomial.map_ne_zero_iff (show Function.Injective Complex.ofRealHom from
    Complex.ofReal_injective)).mpr hp0
  have hv1 : v = 1 := by
    apply affine_roots_slope hc h2 hv (b := (b : ℂ))
    intro z hz
    have hc' := congrArg (fun q : ℝ[X] ↦ (q.map Complex.ofRealHom).eval z) hy
    simp [map_comp, eval_comp, show (p.map Complex.ofRealHom).eval z = 0 from hz] at hc'
    exact hc'
  subst v
  simp only [map_one, one_mul] at hy
  have hLC := congrArg leadingCoeff hy
  rw [leadingCoeff_comp (by simp), leadingCoeff_X_add_C, one_pow, mul_one,
     leadingCoeff_mul, leadingCoeff_C] at hLC
  exact hw (mul_right_cancel₀ hp.ne' (hLC.symm.trans (one_mul _).symm))

end
end
end ConductorCutoffs
