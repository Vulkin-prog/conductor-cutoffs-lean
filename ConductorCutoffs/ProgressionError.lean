module

public import ConductorCutoffs.PrimitiveMean
public import PrimeVariance.Ramanujan

/-! # A single progression with simultaneous divisibility and unit restrictions -/

namespace ConductorCutoffs.Signs
open Real Finset Filter ArithmeticFunction PrimeVariance
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {d e f g j k l m n p q r x z : ℕ} {a : ℤ} {X Y M N V Q D : ℝ}
open FreeNumerator
variable {F G : ℕ → ℝ}
variable {i t u v : ℕ} {u₀ v₀ : ℝ}

def diffMean (X : ℝ) (t : ℕ) (F : ℕ → ℝ) :=
  ∑ n ∈ box X, F n - X * avg t F

theorem diff_sum (t : ℕ) (X : ℝ) (s : Finset ℕ) (w : ℕ → ℝ) (A : ℕ → ℕ → ℝ) :
    diffMean X t (fun n ↦ ∑ i ∈ s, w i * A i n) =
      ∑ i ∈ s, w i * diffMean X t (A i) := by
  simp only [diffMean,avg,Finset.sum_div,mul_sum,← mul_div_assoc,mul_sub,sum_sub_distrib]
  rw [sum_comm]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem diff_bound (t : ℕ) (X : ℝ) (s : Finset ℕ) (w : ℕ → ℝ) (A : ℕ → ℕ → ℝ)
    (hu : 0 ≤ u₀) (hw : ∑ i ∈ s, |w i| ≤ v₀)
    (ha : ∀ i ∈ s, |diffMean X t (A i)| ≤ u₀) :
    |diffMean X t (fun n ↦ ∑ i ∈ s, w i * A i n)| ≤ v₀ * u₀ := by
  rw [diff_sum]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hw hu))
  rw [sum_mul]
  exact sum_le_sum fun i hi ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ha i hi) (abs_nonneg _)

def progression (a : ℤ) (m d k n : ℕ) :=
  if k ∣ n ∧ (a:ZMod d) = ↑(m*n) then (1:ℝ) else 0

theorem progress_cycle (a : ℤ) (m d k : ℕ) :
    Cycle (k.lcm d) (progression a m d k) := by
  intro i j hh
  have he := (ZMod.natCast_eq_natCast_iff ..).mp hh
  have hu := he.dvd_iff (Nat.dvd_lcm_left ..)
  have hv := (ZMod.natCast_eq_natCast_iff ..).mpr ((he.of_dvd (Nat.dvd_lcm_right ..)).mul_left m)
  simp only [progression,hu,hv]

theorem progress_sum (a : ℤ) (hm : m.Coprime d) (k : ℕ) :
    ∑ n ∈ Finset.range (k.lcm d), |progression a m d k n| ≤ 1 := by
  have hp (n : ℕ) : |progression a m d k n| =
      if k ∣ n ∧ (a:ZMod d) = ↑(m*n) then (1:ℝ) else 0 := by
    unfold progression
    split <;> simp
  simp_rw [hp]
  rw [sum_boole,Nat.cast_le_one,card_le_one]
  intro i hi j hj
  obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp hi
  obtain ⟨hj,h₃,h₄⟩ := mem_filter.mp hj
  apply Nat.ModEq.eq_of_lt_of_lt _ (mem_range.mp hi) (mem_range.mp hj)
  exact Nat.modEq_and_modEq_iff_modEq_lcm.mp
    ⟨(Nat.modEq_zero_iff_dvd.mpr h₁).trans (Nat.modEq_zero_iff_dvd.mpr h₃).symm,
     Nat.ModEq.cancel_left_of_coprime hm.symm
       ((ZMod.natCast_eq_natCast_iff ..).mp (h₂.symm.trans h₄))⟩

theorem progress_error (a : ℤ) (ht : 0 < t) (hd : d ∣ t) (hk : k ∣ t)
    (hm : m.Coprime d) (hX : 0 ≤ X) :
    |diffMean X t (progression a m d k)| ≤ 2 := by
  have hc := progress_cycle a m d k
  have hu := Nat.lcm_dvd hk hd
  have hp := Nat.pos_of_dvd_of_pos hu ht
  rw [diffMean,hc.same_mean hu ht]
  refine (hc.interval hp hX).trans ?_
  rw [avg,mul_assoc,mul_div_cancel₀ _ (by positivity)]
  linarith [progress_sum a hm k]

theorem mu_bound (j : ℕ) : |(moebius j:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one

def unitProgress (a : ℤ) (m d t n : ℕ) :=
  if n.Coprime t ∧ (a:ZMod d) = ↑(m*n) then (1:ℝ) else 0

theorem unit_error (a : ℤ) (ht : 0 < t) (hd : d ∣ t) (hm : m.Coprime d) (hX : 0 ≤ X) :
    |diffMean X t (unitProgress a m d t)| ≤ t.divisors.card * 2 := by
  have he : unitProgress a m d t =
      fun n ↦ ∑ k ∈ t.divisors, (moebius k:ℝ)*progression a m d k n := by
    funext n
    by_cases h : (a:ZMod d) = ↑(m*n)
    · simp only [progression,unitProgress,h,and_true,mul_ite,mul_one,mul_zero,
        ← sum_filter,moebius_coprime ht.ne']
    · simp only [progression,unitProgress,h,and_false,ite_false,mul_zero,sum_const_zero]
  rw [he]
  refine diff_bound _ _ _ _ _ two_pos.le ?_
    (fun k hk ↦ progress_error a ht hd (Nat.dvd_of_mem_divisors hk) hm hX)
  simpa using sum_le_sum (s := t.divisors) (fun i _ ↦ mu_bound i)

end
end
end ConductorCutoffs.Signs
