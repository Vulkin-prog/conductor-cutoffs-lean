module

public import ConductorCutoffs.Cycles
public import FreeNumerator.BoxPeriod

/-! # Incomplete periods controlled by the full absolute mean -/

namespace ConductorCutoffs.Signs
open Real Finset Filter ArithmeticFunction PrimeVariance
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {d e f g h j k l m n p q r x z : ℕ} {a : ℤ} {X Y M N V Q D : ℝ}
open FreeNumerator
variable {F G : ℕ → ℝ}

open FreeNumerator.Weights

theorem Cycle.run (hf : Cycle d F) (hd : 0 < d) (k : ℕ) :
    ∑ i ∈ range d, F (k+i) = ∑ n ∈ range d, F n := by
  let : NeZero d := ⟨hd.ne'⟩
  rw [← FreeNumerator.sum_val,← FreeNumerator.sum_val]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft (k:ZMod d)) (fun u ↦ F u.val))
  refine sum_congr rfl fun i _ ↦ hf ?_
  rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  rfl

theorem Cycle.runs (hf : Cycle d F) (hd : 0 < d) (k K : ℕ) :
    ∑ i ∈ range (K*d), F (k+i) = K * ∑ n ∈ range d, F n := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    simp_rw [← Nat.add_assoc k (K*d)]
    rw [hf.run hd]

theorem Cycle.periods (hf : Cycle d F) (hd : 0 < d) (hX : 0 ≤ X) :
    |(∑ m ∈ box X, F m) - (Weights.periods X d:ℝ)*∑ n ∈ range d, F n| ≤
      ∑ n ∈ range d, |F n| := by
  obtain ⟨k,hk⟩ := (Segment.all X).ap.sum (by decide : 0 < 1) F
  simp only [mul_one] at hk
  obtain ⟨h₁,h₂⟩ := FreeNumerator.Examples.period_length hX hd
  let r := (box X).card - Weights.periods X d*d
  have hr : r ≤ d := by unfold r; omega
  rw [hk,show (box X).card = Weights.periods X d*d+r from (Nat.add_sub_of_le h₁).symm,
    sum_range_add,hf.runs hd,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simp_rw [← Nat.add_assoc k]
  exact (sum_le_sum_of_subset_of_nonneg (range_mono hr) (fun _ _ _ ↦ abs_nonneg _)).trans_eq
    (hf.abs.run hd _)

theorem Cycle.interval (hf : Cycle d F) (hd : 0 < d) (hX : 0 ≤ X) :
    |(∑ m ∈ box X, F m) - X * avg d F| ≤ 2*d*avg d (fun m ↦ |F m|) := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hh : |(Weights.periods X d:ℝ)-X/d| ≤ 1 := by
    unfold Weights.periods
    rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le (by positivity : 0 ≤ X/d)))]
    linarith [Nat.lt_floor_add_one (X/d)]
  rw [avg,avg,← mul_div_assoc,mul_div_right_comm,
    show 2*d*((∑ n ∈ range d, |F n|)/d) = 2*(∑ n ∈ range d, |F n|) by field_simp,two_mul]
  refine (abs_sub_le _ ((Weights.periods X d:ℝ)*∑ n ∈ range d, F n) _).trans
    (add_le_add (hf.periods hd hX) ?_)
  rw [← sub_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans (abs_sum_le_sum_abs ..)

end
end
end ConductorCutoffs.Signs
