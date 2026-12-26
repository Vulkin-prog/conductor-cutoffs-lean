module

public import ConductorCutoffs.OddSupply

/-! # A uniform count of units in real dyadic intervals

For each divisor the floor error is at most one, and is also bounded
by the scaled length. Taking the geometric mean gives a uniform
square-root error controlled by the same weight as the conductor count.
-/

namespace ConductorCutoffs.Examples
open Finset FreeNumerator Real ArithmeticFunction
open scoped Moebius Classical

@[expose] public section
noncomputable section

def copSet (X : ℝ) (q : ℕ) := (box X).filter (Nat.Coprime · q)
def density (q : ℕ) := (q.totient:ℝ) / q

variable {X Y : ℝ} {d q : ℕ}

theorem floor_cost (hx : 0 ≤ X) :
    |((box X).card:ℝ) - X| ≤ √X := by
  by_cases hh : 1 ≤ X
  · have hl := band_size hx (by linarith : X ≤ 2*X)
    rw [show 2*X-X = X by ring] at hl
    exact hl.trans (by simpa using sqrt_le_sqrt hh)
  · have hu := card_box hx
    refine le_trans (b := X) (abs_le.mpr ⟨?_,by linarith⟩) (le_sqrt_of_sq_le ?_)
    · linarith [Nat.cast_nonneg (α := ℝ) (box X).card]
    · nlinarith

theorem multiples_error (hx : 0 ≤ X) (hd : 0 < d) :
    |(((box X).filter (d ∣ ·)).card:ℝ) - X/d| ≤ √X * (√(d:ℝ))⁻¹ := by
  have he := multiple_size hx (by positivity : 0 ≤ 2*X) hd
  rw [mul_div_assoc] at he
  rw [show ((box X).filter (d ∣ ·)).card = (box (X/d)).card from he]
  simpa only [sqrt_div hx, div_eq_mul_inv (√X)] using floor_cost
    (by positivity : 0 ≤ X/d)

theorem unit_expansion (hq : 0 < q) (X : ℝ) :
    ((copSet X q).card:ℝ) =
      ∑ d ∈ q.divisors, (μ d:ℝ) * ((box X).filter (d ∣ ·)).card := by
  apply Complex.ofReal_injective
  simpa only [copSet,sum_const,nsmul_eq_mul,mul_one,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_intCast] using
    sieve_identity hq (box X) (fun _ ↦ 1)

theorem density_expansion (hq : 0 < q) (X : ℝ) :
    X * density q = ∑ d ∈ q.divisors, (μ d:ℝ) * (X/d) := by
  have hh := congrArg (fun u : ArithmeticFunction ℝ ↦ u q) (coe_moebius_mul_coe_id ℝ)
  simp only [ArithmeticFunction.mul_apply,intCoe_apply,natCoe_apply,
    ArithmeticFunction.id_apply,totient_apply] at hh
  rw [Nat.sum_divisorsAntidiagonal (fun d j ↦ (μ d:ℝ) * j)] at hh
  rw [density,← hh,sum_div,mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  have hp := Nat.pos_of_mem_divisors hd
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by positivity)]
  field_simp

theorem unit_error (hq : 0 < q) (hx : 0 ≤ X) :
    |((copSet X q).card:ℝ) - X*density q| ≤ √X * mass q := by
  rw [unit_expansion hq,density_expansion hq,← sum_sub_distrib,mass,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d hd ↦ ?_)
  rw [← mul_sub,abs_mul]
  have hm : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
  exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans
    (multiples_error hx (Nat.pos_of_mem_divisors hd))

end
end
end ConductorCutoffs.Examples
