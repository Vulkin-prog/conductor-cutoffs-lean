module

public import ConductorCutoffs.Law
public import FreeNumerator.Reconstruction

/-! # The common projection before splitting into blocks

We use the variable-region sums in FreeNumerator, with their full
coefficients and real cutoffs. The normalizations below identify their
difference with the kernel of this paper for all m, including nonunits.
-/

namespace ConductorCutoffs
open Finset FreeNumerator FreeNumerator.Conduct PrimeVariance
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {q k d f n : ℕ} {c : ℤ} {r : ℕ} {F D : ℝ}

theorem cond_cast (h : (c:ZMod q) = r) (F : ℝ) (m n : ℕ) :
    condKernel q c F m n = chiDelta F q r (m*n) := by
  simp only [condKernel,chiDelta,unitTerm,zeta,h,eq_comm (a := (r:ZMod q)),
    div_eq_mul_inv,mul_comm _ (q.totient:ℂ)⁻¹]

theorem phase_offset [NeZero q] (hn : n.Coprime q) (h : (c:ZMod q) = r) (m k : ℕ) :
    additiveTerm q (offset q c m n) k =
      conj (ray q k m)*recPhase q ((r:ZMod q)*k) n := by
  have hp := (ZMod.isUnit_iff_coprime n q).mpr hn
  have he : (offset q c m n : ZMod q) = r * (n:ZMod q)⁻¹ - m := by
    apply hp.mul_right_cancel
    rw [offset_mul hn (dvd_refl q),h,Nat.cast_mul,sub_mul,mul_assoc,
      ZMod.inv_mul_of_unit _ hp,mul_one]
  rw [additiveTerm,recPhase,ite_eq_left hn,ray_ch (NeZero.pos _)]
  rw [show (k:ℝ) * ((offset q c m n:ℝ)/q) =
    (((k:ℤ)*offset q c m n:ℤ):ℝ) / q by push_cast; ring]
  rw [← PrimeVariance.phase_std,← ch_std,Int.cast_mul,Int.cast_natCast,he,mul_sub,ch_sub]
  rw [mul_comm _ (conj _)]
  congr 2
  ring

theorem den_cast [NeZero q] (h : (c:ZMod q) = r) (D : ℝ) (m n : ℕ) :
    denKernel q c D m n = upper D q r m n := by
  by_cases hn : n.Coprime q
  · rw [denKernel,ite_eq_left hn,upper,div_eq_mul_inv,mul_comm]
    exact congrArg (_ * ·) (sum_congr rfl fun k _ ↦ phase_offset hn h m k)
  · simp [denKernel,hn,upper,recPhase]

theorem kernel_cast [NeZero q] (h : (c:ZMod q) = r) (F D : ℝ) (m n : ℕ) :
    kernel q c F D m n = chiDelta F q r (m*n) - upper D q r m n := by
  rw [kernel,cond_cast h,den_cast h]

/-- Difference of the two retaining multipliers, written using low cutoffs. -/
def sign (F D : ℝ) (f d : ℕ) : ℂ :=
  (if (d:ℝ) ≤ D then 1 else 0) - (if (f:ℝ) ≤ F then 1 else 0)

theorem sign_le (F D : ℝ) (f d : ℕ) : ‖sign F D f d‖ ≤ 1 := by
  unfold sign
  split_ifs <;> simp

theorem sign_support (h : f ∣ d) (hd : 0 < d) (hne : sign F D f d ≠ 0) :
    min F D < (d:ℝ) ∧ (f:ℝ) ≤ max F D := by
  have hfd : (f:ℝ) ≤ d := Nat.cast_le.mpr (Nat.le_of_dvd hd h)
  unfold sign at hne
  split_ifs at hne <;> simp at hne
  · exact ⟨lt_of_le_of_lt (min_le_left ..) (by linarith),hfd.trans
      (le_trans (by assumption) (le_max_right ..))⟩
  · exact ⟨lt_of_le_of_lt (min_le_right ..) (by linarith),le_trans
      (by assumption) (le_max_left ..)⟩

namespace Proj

def coeff (q c : ℕ) (F D : ℝ) (n k : ℕ) (χ : DC q) :=
  sign F D χ.conductor (denom q k) * zeta c n χ * coef χ k

theorem proj_eq (q c : ℕ) [NeZero q] (F D : ℝ) (n k : ℕ) :
    ∑ χ : DC q, coeff q c F D n k χ =
      (if (denom q k:ℝ) ≤ D then project univ (zeta c n : DC q → ℂ) k else 0) -
        project (pool (upto F) q) (zeta c n) k := by
  have he (χ : DC q) : χ.conductor ∈ upto F ↔ (χ.conductor:ℝ) ≤ F := by
    have hh := Nat.pos_of_ne_zero χ.conductor_ne_zero
    rw [upto,mem_Ioc,and_iff_right hh,Nat.le_floor_iff' hh.ne']
  simp only [project,coeff,sign,pool,sum_filter,he,sub_mul,ite_mul,one_mul,zero_mul,
    sum_sub_distrib]
  split <;> simp

theorem expansion [NeZero q] (hr : r.Coprime q) (F D : ℝ) (m n : ℕ) :
    (q:ℂ)*(chiDelta F q r (m*n) - upper D q r m n) =
      ∑ k ∈ range q, conj (ray q k m) * ∑ χ : DC q, coeff q r F D n k χ := by
  rw [discrepancy hr,lowSet,sum_filter,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by rw [proj_eq, mul_sub,mul_ite,mul_zero]

end Proj

end
end
end ConductorCutoffs
