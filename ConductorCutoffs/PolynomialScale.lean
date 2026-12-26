module

public import ConductorCutoffs.Lattice
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Polynomial values on the dyad of §9 -/

namespace ConductorCutoffs
open Polynomial Finset Filter

@[expose] public section
noncomputable section

def dyad (Y : ℝ) : Finset ℕ := Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊

theorem mem_dyad {Y : ℝ} (h : 0 ≤ Y) {n : ℕ} :
    n ∈ dyad Y ↔ Y < n ∧ (n : ℝ) ≤ 2*Y := by
  rw [dyad, mem_Ioc, Nat.floor_lt h, Nat.le_floor_iff (by positivity)]

theorem dyad_scale {Y : ℝ} (h : 0 ≤ Y) {n : ℕ} (hn : n ∈ dyad Y) :
    OnScale (Y/2) n := by
  obtain ⟨hl,hu⟩ := (mem_dyad h).mp hn
  exact ⟨by linarith, by linarith⟩

/-- Conditions on the integer polynomial in Theorem 9.2 and Lemma 9.3. -/
structure AdmissiblePoly (P : ℤ[X]) : Prop where
  degree : 2 ≤ P.natDegree
  lead : 0 < P.leadingCoeff
  roots : TwoRoots (P.map (Int.castRingHom ℂ))

def realPoly (P : ℤ[X]) : ℝ[X] := P.map (Int.castRingHom ℝ)

def intValue (P : ℤ[X]) (n : ℕ) := P.eval (n : ℤ)

variable {P : ℤ[X]}

theorem real_degree (P : ℤ[X]) : (realPoly P).natDegree = P.natDegree :=
  natDegree_map_eq_of_injective (f := Int.castRingHom ℝ) Int.cast_injective _

theorem real_leading (P : ℤ[X]) : (realPoly P).leadingCoeff = P.leadingCoeff :=
  leadingCoeff_map_of_injective (f := Int.castRingHom ℝ) Int.cast_injective _

theorem real_eval (P : ℤ[X]) (n : ℕ) :
    (realPoly P).eval (n : ℝ) = intValue P n := by
  rw [realPoly, eval_map, ← Int.cast_natCast]
  exact eval₂_at_apply (Int.castRingHom ℝ) (n : ℤ)

namespace AdmissiblePoly

theorem degree_eq (h : AdmissiblePoly P) :
    (realPoly P).natDegree = P.natDegree - 2 + 2 :=
  (real_degree P).trans (Nat.sub_add_cancel h.degree).symm

theorem lead_real (h : AdmissiblePoly P) : 0 < (realPoly P).leadingCoeff := by
  rw [real_leading]
  exact Int.cast_pos.mpr h.lead

theorem roots_real (h : AdmissiblePoly P) :
    TwoRoots ((realPoly P).map Complex.ofRealHom) := by
  rw [realPoly, Polynomial.map_map, RingHom.ext_int
    (Complex.ofRealHom.comp (Int.castRingHom ℝ)) (Int.castRingHom ℂ)]
  exact h.roots

def denominator (P : ℤ[X]) := P.leadingCoeff * (P.natDegree : ℤ)

theorem den_pos (h : AdmissiblePoly P) : 0 < denominator P :=
  mul_pos h.lead (Int.natCast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) h.degree))

theorem shift_eq (P : ℤ[X]) :
    shift (realPoly P) = (P.coeff (P.natDegree - 1) : ℝ) / denominator P := by
  rw [shift, real_degree, real_leading, realPoly, coeff_map, denominator]
  simp

/-- A real threshold can be used uniformly for all nontrivial ratios. -/
theorem eventually_large (P : ℤ[X]) :
    ∀ᶠ Y : ℝ in atTop, 0 ≤ Y ∧ LargeScale (realPoly P) (Y/2) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (2 * |shift (realPoly P)|)] with Y h₁ h₂
  exact ⟨by linarith, by linarith, by linarith⟩

def ratioConstant (P : ℤ[X]) :=
  (offsets (realPoly P) (denominator P)).card * P.natDegree

/-- Cross-multiplied form, valid even when the ratio is nonpositive. -/
theorem count_equation (h : AdmissiblePoly P) {Y w : ℝ} (hy : 0 ≤ Y)
    (hh : LargeScale (realPoly P) (Y/2)) (hw : w ≠ 1)
    {S : Finset (ℕ × ℕ)} (hs : S ⊆ dyad Y ×ˢ dyad Y)
    (he : ∀ t ∈ S, (intValue P t.1 : ℝ) = w * intValue P t.2) :
    S.card ≤ ratioConstant P := by
  rw [ratioConstant, ← real_degree P]
  apply lattice_count h.degree_eq h.lead_real h.roots_real h.den_pos (shift_eq P) hh hw
  · intro t ht
    obtain ⟨ha,hb⟩ := mem_product.mp (hs ht)
    exact ⟨dyad_scale hy ha,dyad_scale hy hb⟩
  · intro t ht
    rw [real_eval, real_eval, he t ht]

end AdmissiblePoly

def quotientPairs (P : ℤ[X]) (Y w : ℝ) :=
  (dyad Y ×ˢ dyad Y).filter fun t ↦ (intValue P t.1 : ℝ) / intValue P t.2 = w

/-- Lemma 9.3 of the article. The constant precedes both the scale and the ratio. -/
theorem ratio_pairs (h : AdmissiblePoly P) :
    ∃ D : ℕ, ∀ᶠ Y : ℝ in atTop, ∀ w : ℝ, 0 < w → w ≠ 1 →
      (quotientPairs P Y w).card ≤ D := by
  refine ⟨AdmissiblePoly.ratioConstant P, ?_⟩
  filter_upwards [AdmissiblePoly.eventually_large P] with Y hy w hw hn
  apply h.count_equation hy.1 hy.2 hn (filter_subset _ _)
  intro t ht
  have he := (mem_filter.mp ht).2
  have hb : (intValue P t.2 : ℝ) ≠ 0 := by
    intro he'
    rw [he', div_zero] at he
    exact hw.ne he
  exact (div_eq_iff hb).mp he

end
end
end ConductorCutoffs
