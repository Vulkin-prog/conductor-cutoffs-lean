module

public import ConductorCutoffs.DivisorProfile
public import PrimeVariance.Ramanujan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sum over all additive denominators dividing e

Only a complete geometric sum is required. In particular k = 0
is present for the cumulative computation and has denominator one.
-/

namespace ConductorCutoffs
open Finset PrimeVariance

@[expose] public section
noncomputable section

def reducedDen (q k : ℕ) := q / q.gcd k

def additiveTerm (q : ℕ) (z : ℤ) (k : ℕ) := phase (k * (z / (q:ℝ)))

def addBlock (q : ℕ) (z : ℤ) (d : ℕ) :=
  ∑ k ∈ range q with reducedDen q k = d, additiveTerm q z k

variable {q d e : ℕ}

theorem reducedDen_dvd (q k : ℕ) : reducedDen q k ∣ q :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

theorem reducedDen_iff (hq : 0 < q) (he : e ∣ q) (k : ℕ) :
    reducedDen q k ∣ e ↔ q/e ∣ k := by
  rw [reducedDen, Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _)
    (Nat.gcd_pos_of_pos_left _ hq),mul_comm (q.gcd k),
    ← Nat.div_dvd_iff_dvd_mul he (Nat.pos_of_dvd_of_pos he hq),
    Nat.dvd_gcd_iff, and_iff_right (Nat.div_dvd_of_dvd he)]

theorem add_cumulative (hq : 0 < q) (he : e ∣ q) (z : ℤ) :
    ∑ d ∈ e.divisors, addBlock q z d =
      if (e:ℤ) ∣ z then (e:ℂ) else 0 := by
  have he0 := Nat.pos_of_dvd_of_pos he hq
  have hh : (range q).filter (fun k ↦ reducedDen q k ∈ e.divisors) =
      (range q).filter (fun k ↦ q/e ∣ k) := by
    ext k
    simp only [mem_filter,Nat.mem_divisors,he0.ne',ne_eq,not_false_eq_true,
      and_true,reducedDen_iff hq he]
  unfold addBlock
  rw [sum_blocks,hh,sum_multiples_range hq (Nat.div_dvd_of_dvd he),
    Nat.div_div_self he hq.ne',← phase_complete he0]
  refine sum_congr rfl fun k _ ↦ ?_
  unfold additiveTerm
  rw [Nat.cast_mul,Nat.cast_div he (by positivity)]
  congr 1
  field_simp

theorem add_above (hq : 0 < q) (z : ℤ) (D : ℝ) :
    ∑ d ∈ q.divisors with D < (↑(d:ℕ):ℝ), addBlock q z d =
      ∑ k ∈ range q with D < (reducedDen q k:ℝ), additiveTerm q z k := by
  unfold addBlock
  rw [sum_blocks]
  refine sum_congr (filter_congr fun k _ ↦ ?_) fun _ _ ↦ rfl
  rw [mem_filter,and_iff_right (Nat.mem_divisors.mpr ⟨reducedDen_dvd _ _,hq.ne'⟩)]

/-- Integer representative of c/n - m modulo q. -/
def offset (q : ℕ) (c : ℤ) (m n : ℕ) : ℤ := c * n.gcdA q - m

theorem offset_mul {n : ℕ} (hn : n.Coprime q) (he : e ∣ q) (c : ℤ) (m : ℕ) :
    (offset q c m n : ZMod e) * n = c - ↑(m*n) := by
  have hx := congrArg (Int.cast (R := ZMod e)) (Nat.gcd_eq_gcd_ab n q)
  rw [hn.gcd_eq_one] at hx
  have hq : (q : ZMod e) = 0 := by
    rw [← Int.cast_natCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.ofNat_dvd.mpr he
  push_cast at hx
  rw [hq,zero_mul,add_zero] at hx
  rw [offset,Int.cast_sub,Int.cast_mul,Int.cast_natCast, Nat.cast_mul, sub_mul, mul_assoc,
    mul_comm (↑(n.gcdA q) : ZMod e),← hx, mul_one]

theorem offset_dvd {n : ℕ} (hn : n.Coprime q) (he : e ∣ q) (c : ℤ) (m : ℕ) :
    (e : ℤ) ∣ offset q c m n ↔ (c : ZMod e) = ↑(m*n) := by
  have hu := (ZMod.isUnit_iff_coprime n e).mpr (hn.of_dvd_right he)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← sub_eq_zero (a := (c:ZMod e)), ← offset_mul hn he]
  exact ⟨fun h ↦ by rw [h,zero_mul],fun h ↦ hu.mul_right_cancel (h.trans (zero_mul _).symm)⟩

end
end
end ConductorCutoffs
