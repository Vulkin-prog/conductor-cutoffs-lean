module

public import ConductorCutoffs.PolynomialValues
public import ConductorCutoffs.Multiplicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Subsets and common divisors in Theorem 9.2 -/

namespace ConductorCutoffs
open Polynomial Finset

@[expose] public section
noncomputable section

def dividedValue (P : ℤ[X]) (d n : ℕ) := (intValue P n).toNat / d

def dividedIndex (P : ℤ[X]) (d : ℕ) (S : Finset ℕ) (n : S) :=
  dividedValue P d n.val

def dividedSet (P : ℤ[X]) (d : ℕ) (S : Finset ℕ) : Finset ℚ :=
  S.image fun n ↦ (dividedValue P d n : ℚ)

/-- The hypotheses on the subset and common divisor, including the scale. -/
structure DividedDyad (P : ℤ[X]) (Y : ℝ) (S : Finset ℕ) (d : ℕ) : Prop where
  poly : AdmissiblePoly P
  large : 2 ≤ Y
  far : FarScale (realPoly P) (Y/2)
  sub : S ⊆ dyad Y
  pos : 0 < d
  divides : ∀ n ∈ S, (d : ℤ) ∣ intValue P n

namespace DividedDyad

variable {P : ℤ[X]} {Y : ℝ} {S : Finset ℕ} {d n m : ℕ}

theorem mem (h : DividedDyad P Y S d) (hn : n ∈ S) : OnScale (Y/2) n :=
  dyad_scale (by linarith [h.large]) (h.sub hn)

theorem lower (h : DividedDyad P Y S d) (hn : n ∈ S) :
    (realPoly P).leadingCoeff / 2 * (Y/2)^(realPoly P).natDegree ≤ (intValue P n : ℝ) := by
  rw [← real_eval]
  exact h.far.eval_lower h.poly.degree_eq h.poly.lead_real (h.mem hn)

theorem upper (h : DividedDyad P Y S d) (hn : n ∈ S) :
    (intValue P n : ℝ) ≤ shapeSize (realPoly P) * (Y/2)^(realPoly P).natDegree := by
  rw [← real_eval]
  exact (le_abs_self _).trans (eval_bound h.far.toLargeScale (h.mem hn))

theorem positive (h : DividedDyad P Y S d) (hn : n ∈ S) : 0 < intValue P n := by
  have hp := h.poly.lead_real
  have hy : 0 < Y := by linarith [h.large]
  exact (Int.cast_pos (R := ℝ)).mp (lt_of_lt_of_le (by positivity) (h.lower hn))

theorem restore (h : DividedDyad P Y S d) (hn : n ∈ S) :
    (dividedValue P d n : ℝ) * d = intValue P n := by
  have he := Int.toNat_of_nonneg (h.positive hn).le
  have hd : d ∣ (intValue P n).toNat := by
    apply Int.ofNat_dvd.mp
    rw [he]
    exact h.divides n hn
  rw [dividedValue, ← Nat.cast_mul, Nat.div_mul_cancel hd, ← Int.cast_natCast, he]

theorem val_pos (h : DividedDyad P Y S d) (hn : n ∈ S) : 0 < dividedValue P d n := by
  have h0 := (Int.cast_pos (R := ℝ)).mpr (h.positive hn)
  rw [← h.restore hn] at h0
  exact Nat.cast_pos.mp (pos_of_mul_pos_left h0 (Nat.cast_nonneg _))

theorem index_inj (h : DividedDyad P Y S d) : Function.Injective (dividedIndex P d S) := by
  intro m n e
  apply Subtype.ext
  apply h.far.injective h.poly.degree_eq h.poly.lead_real (h.mem m.property) (h.mem n.property)
  change dividedValue P d m.val = dividedValue P d n.val at e
  rw [real_eval, real_eval, ← h.restore m.property, ← h.restore n.property, e]

theorem index_mem (P : ℤ[X]) (S : Finset ℕ) (d : ℕ) (i : S) :
    (dividedIndex P d S i : ℚ) ∈ dividedSet P d S :=
  mem_image_of_mem _ i.property

def D (P : ℤ[X]) := 1 + (AdmissiblePoly.ratioConstant P : ℝ)

theorem D_one (P : ℤ[X]) : 1 ≤ D P := le_add_of_nonneg_right (Nat.cast_nonneg _)

/-- Quotients on the divided image lift to quotients on the full dyad. -/
theorem multiplicity (h : DividedDyad P Y S d) : RatioBound (dividedSet P d S) (D P) := by
  refine ⟨D_one P, ?_, ?_⟩
  · intro a ha
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
    exact Nat.cast_pos.mpr (h.val_pos hn)
  intro w _ hw
  let T := (dyad Y ×ˢ dyad Y).filter
    (fun p ↦ (intValue P p.1 : ℝ) = (w : ℝ) * intValue P p.2)
  have hc : T.card ≤ AdmissiblePoly.ratioConstant P :=
    h.poly.count_equation (by linarith [h.large]) h.far.toLargeScale
      (show (w : ℝ) ≠ 1 by exact_mod_cast hw) (filter_subset _ _)
      (fun _ ht ↦ (mem_filter.mp ht).2)
  refine le_trans ?_ ((Nat.cast_le.mpr hc).trans (le_add_of_nonneg_left zero_le_one))
  apply Nat.cast_le.mpr
  apply card_le_card_of_surjOn (fun p ↦ ((dividedValue P d p.1 : ℚ), (dividedValue P d p.2 : ℚ)))
  rintro ⟨a,b⟩ hab
  obtain ⟨⟨ha,hb⟩,he⟩ := mem_ratioFiber.mp hab
  obtain ⟨m,hm,rfl⟩ := mem_image.mp ha
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hb
  refine ⟨(m,n), mem_filter.mpr ⟨mem_product.mpr ⟨h.sub hm,h.sub hn⟩,?_⟩,rfl⟩
  have hne := (Nat.cast_pos (α := ℚ)).mpr (h.val_pos hn)
  have eq : (dividedValue P d m : ℝ) = (w : ℝ) * dividedValue P d n := by
    exact_mod_cast (div_eq_iff hne.ne').mp he
  dsimp only
  rw [← h.restore hm, ← h.restore hn, eq, mul_assoc]

end DividedDyad

end
end
end ConductorCutoffs
