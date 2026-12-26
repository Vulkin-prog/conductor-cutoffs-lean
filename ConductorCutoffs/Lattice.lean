module

public import ConductorCutoffs.AffineRoots
public import ConductorCutoffs.Determinant
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting the lattice points for Lemma 9.3

There are finitely many possible determinants, each giving an affine
line on which the polynomial equation has at most its degree many roots.
The constant is uniform in the nontrivial ratio and in the dyad.
-/

namespace ConductorCutoffs
open Polynomial Finset

@[expose] public section
noncomputable section

def latticeDet (d z : ℤ) (a t : ℕ × ℕ) : ℤ :=
  d * ((t.1 : ℤ) * a.2 - (a.1 : ℤ) * t.2) +
  z * ((t.1 : ℤ) + a.2 - a.1 - t.2)

variable {p : ℝ[X]} {d z : ℤ} {S : Finset (ℕ × ℕ)} {H w : ℝ}

theorem det_cast (hd : 0 < d) (hs : shift p = (z : ℝ)/d) (a t : ℕ × ℕ) :
    (latticeDet d z a t : ℝ) = d * (center p t.1 * center p a.2 -
        center p a.1 * center p t.2) := by
  unfold latticeDet center
  rw [hs]
  push_cast
  field_simp
  ring

def offsets (p : ℝ[X]) (d : ℤ) : Finset ℤ :=
  Icc (-⌈d * detLimit p⌉) ⌈d * detLimit p⌉

theorem on_line {a t : ℕ × ℕ} {e : ℤ} (hd : 0 < d) (hs : shift p = (z : ℝ)/d)
    (hy : 0 < center p a.2) (he : latticeDet d z a t = e) :
    (t.1 : ℝ) = (center p a.1 / center p a.2) * t.2 +
      ((center p a.1 / center p a.2) * shift p - shift p +
        e / ((d : ℝ) * center p a.2)) := by
  rw [← he, det_cast hd hs]
  field_simp
  unfold center
  ring

theorem count_line {v b : ℝ} (hp : 0 < p.leadingCoeff)
    (h2 : TwoRoots (p.map Complex.ofRealHom)) (hw : w ≠ 1) (hv : 0 < v)
    (hs : ∀ t ∈ S, (t.1 : ℝ) = v * t.2 + b)
    (he : ∀ t ∈ S, p.eval (t.1 : ℝ) = w * p.eval (t.2 : ℝ)) : S.card ≤ p.natDegree := by
  classical
  let q := linePoly p v b w
  refine le_trans ?_ ((q.roots.toFinset_card_le.trans (card_roots' q)).trans
    (line_degree p v b w))
  apply card_le_card_of_injOn (fun t ↦ (t.2 : ℝ))
  · intro t ht
    rw [mem_coe, Multiset.mem_toFinset, mem_roots (line_nonzero hp h2 hv hw)]
    simp only [IsRoot.def, linePoly, Polynomial.eval_sub, eval_comp, eval_add, eval_mul,
      eval_X, eval_C, ← hs t ht, he t ht, sub_self]
  · intro t ht u hu ht'
    change (t.2 : ℝ) = u.2 at ht'
    exact Prod.ext (Nat.cast_injective (R := ℝ) (by rw [hs t ht, hs u hu, ht']))
      (Nat.cast_injective ht')

theorem lattice_count {k : ℕ} (hdeg : p.natDegree = k+2) (hp : 0 < p.leadingCoeff)
    (h2 : TwoRoots (p.map Complex.ofRealHom)) (hd : 0 < d) (hs : shift p = (z : ℝ)/d)
    (hh : LargeScale p H) (hw : w ≠ 1)
    (hS : ∀ t ∈ S, OnScale H t.1 ∧ OnScale H t.2)
    (he : ∀ t ∈ S, p.eval (t.1 : ℝ) = w * p.eval (t.2 : ℝ)) :
    S.card ≤ (offsets p d).card * p.natDegree := by
  obtain h | ⟨a, ha⟩ := S.eq_empty_or_nonempty
  · simp [h]
  obtain ⟨hu, hv⟩ := hS a ha
  have h0 := zero_lt_one.trans_le hh.1
  have hy := h0.trans_le (center_lower hh hv)
  have hm : Set.MapsTo (latticeDet d z a) ↑S ↑(offsets p d) := by
    intro t ht
    obtain ⟨hx, hy'⟩ := hS t ht
    have hc := determinant_bound hdeg hp hh hx hy' hu hv (by
      rw [he t ht, he a ha]
      ring)
    rw [mem_coe, offsets, mem_Icc, ← abs_le]
    apply (Int.cast_le (R := ℝ)).mp
    rw [Int.cast_abs, det_cast hd hs, abs_mul, abs_of_pos (by positivity : 0 < (d : ℝ))]
    exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans (Int.le_ceil _)
  rw [card_eq_sum_card_fiberwise hm]
  refine (sum_le_sum (g := fun _ ↦ p.natDegree) fun e _ ↦ ?_).trans (by simp)
  apply count_line hp h2 hw (div_pos (h0.trans_le (center_lower hh hu)) hy)
    (b := (center p a.1 / center p a.2) * shift p - shift p + e / ((d : ℝ) * center p a.2))
  · exact fun _ ht ↦ on_line hd hs hy (mem_filter.mp ht).2
  · exact fun t ht ↦ he t (mem_filter.mp ht).1

end
end
end ConductorCutoffs
