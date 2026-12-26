module

public import ConductorCutoffs.PairedDenominators
public import ConductorCutoffs.Law
public import FreeNumerator.Dyads
public import Mathlib.Data.Nat.Factorization.Basic

/-! # A power of two and an exact additive sum -/

namespace ConductorCutoffs.Examples
open Finset FreeNumerator PrimeVariance Real
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {q m n c : ℕ} {M : ℝ}

theorem even_spike (hm : 1 ≤ M) :
    ∃ j : ℕ, 2^(j+1) ∈ box M := by
  obtain ⟨j,_,ha,hb⟩ := exists_level hm le_rfl
  refine ⟨j,(mem_box (by linarith)).mpr ?_⟩
  push_cast
  rw [pow_succ]
  constructor <;> linarith

def oddPart (q : ℕ) := q / 2^q.factorization 2

def nearClass (q m n : ℕ) := (m + oddPart q)*n

theorem near_unit (hp : 0 < q) (hn : n.Coprime q) (j : ℕ) :
    (nearClass q (2^(j+1)) n).Coprime q := by
  have hh : Nat.Coprime 2 (oddPart q) := Nat.coprime_ordCompl Nat.prime_two hp.ne'
  have ha : Nat.Coprime 2 (2^(j+1)+oddPart q) := by
    rw [add_comm,pow_succ,Nat.coprime_add_mul_right_right]
    exact hh
  have hb : (2^(j+1)+oddPart q).Coprime (oddPart q) := by
    rw [Nat.coprime_add_self_left]
    exact hh.pow_left _
  have he := (ha.symm.pow_right (q.factorization 2)).mul_right hb
  unfold oddPart at he
  rw [Nat.ordProj_mul_ordCompl_eq_self] at he
  exact he.mul_left hn

theorem near_offset (hp : 0 < q) (hn : n.Coprime q) (m e : ℕ) (he : e ∣ q) :
    (e:ℤ) ∣ offset q (nearClass q m n) m n ↔ ¬2 ∣ e := by
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (hn.of_dvd_right he)
  rw [offset_dvd hn he,nearClass,Int.cast_natCast,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,
    hu.mul_left_inj,add_eq_left,ZMod.natCast_eq_zero_iff]
  exact ⟨fun h ht ↦ Nat.not_dvd_ordCompl Nat.prime_two hp.ne' (ht.trans h),
    Nat.dvd_ordCompl_of_dvd_not_dvd he⟩

theorem nonunit_zero [NeZero q] (hc : c.Coprime q) (hm : ¬m.Coprime q) (n : ℕ) (F : ℝ) :
    condKernel q c F m n = 0 := by
  have hu : IsUnit ((c:ℤ) : ZMod q) := by
    rw [Int.cast_natCast]; exact (ZMod.isUnit_iff_coprime _ _).mpr hc
  have hv : ¬IsUnit ((↑(m*n)):ZMod q) :=
    fun h ↦ hm ((ZMod.isUnit_iff_coprime _ _).mp h).coprime_mul_right
  rw [cond_high hu]
  simp only [unitTerm,fun χ : DC q ↦ χ.map_nonunit hv,mul_zero,sum_const_zero,zero_div]

theorem near_kernel [NeZero q] (ht : 2 ∣ q) (hn : n.Coprime q) (j : ℕ) (F D : ℝ) :
    kernel q (nearClass q (2^(j+1)) n) F D (2^(j+1)) n =
      (∑ r ∈ window q D, (r.totient:ℂ)) / q := by
  have hp := NeZero.pos q
  have hm : ¬(2^(j+1)).Coprime q := fun h ↦
    Nat.prime_two.coprime_iff_not_dvd.mp (h.of_dvd_left (dvd_pow_self _ (by omega))) ht
  rw [kernel,nonunit_zero (near_unit hp hn j) hm,denKernel,ite_eq_left hn,
    high_pairs hp ht (near_offset hp hn (2^(j+1))),zero_sub,neg_div,neg_neg]

end
end
end ConductorCutoffs.Examples
