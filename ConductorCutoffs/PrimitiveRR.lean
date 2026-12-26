module

public import ConductorCutoffs.ProgressionError

/-! # Equation (RR) with a uniform error of two times the divisor count times r f -/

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

def divisorWeight (r i : ℕ) := (moebius (r/i):ℝ)*i.totient

theorem weight_bound (r : ℕ) : ∑ i ∈ r.divisors, |divisorWeight r i| ≤ (r:ℝ) := by
  calc
    _ ≤ ∑ i ∈ r.divisors, (i.totient:ℝ) := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [divisorWeight,abs_mul,Nat.abs_cast]
      exact mul_le_of_le_one_left (by positivity) (mu_bound _)
    _ = _ := by rw [← Nat.cast_sum,Nat.sum_totient]

theorem sub_lcm (a : ℤ) (i j n : ℕ) :
    (a:ZMod (i.lcm j)) = n ↔ (a:ZMod i) = n ∧ (a:ZMod j) = n := by
  simpa only [sub_dvd_iff,Int.cast_natCast] using
    (show i.lcm j ∣ (a-n).natAbs ↔ (i ∣ (a-n).natAbs ∧ j ∣ (a-n).natAbs)
      from ⟨fun h ↦ ⟨(Nat.dvd_lcm_left ..).trans h,(Nat.dvd_lcm_right ..).trans h⟩,
        fun h ↦ Nat.lcm_dvd h.1 h.2⟩)

theorem joint_expand (a : ℤ) (hr : r ∣ q) (hm : m.Coprime (q.lcm f)) :
    joint a q r f m = fun n ↦
      ∑ i ∈ r.divisors, divisorWeight r i *
        ∑ j ∈ f.divisors, divisorWeight f j * unitProgress a m (i.lcm j) (q.lcm f) n := by
  funext n
  rw [joint_rewrite a r f n (hm.of_dvd_right (Nat.dvd_lcm_left ..))]
  have hx : (m*n).Coprime (q.lcm f) ↔ n.Coprime (q.lcm f) :=
    Nat.coprime_mul_iff_left.trans (and_iff_right hm)
  simp only [hx]
  by_cases hn : n.Coprime (q.lcm f)
  · have hh := Nat.coprime_mul_iff_left.mpr ⟨hm,hn⟩
    rw [ite_eq_left hn,R_divisors,R_divisors,
      ite_eq_left (hh.of_dvd_right (hr.trans (Nat.dvd_lcm_left ..))),
      ite_eq_left (hh.of_dvd_right (Nat.dvd_lcm_right ..)),sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have hj : unitProgress a m (i.lcm j) (q.lcm f) n =
        if (a:ZMod i) = ↑(m*n) ∧ (a:ZMod j) = ↑(m*n) then (1:ℝ) else 0 := by
      exact if_congr ((and_iff_right hn).trans (sub_lcm ..)) rfl rfl
    rw [hj,divisorWeight,divisorWeight]
    by_cases ei : (a:ZMod i) = ↑(m*n) <;> by_cases ej : (a:ZMod j) = ↑(m*n) <;>
      simp only [ei,ej,true_and,false_and,ite_true,ite_false,mul_zero,zero_mul,mul_one]
  · simp only [unitProgress,hn,false_and,ite_false,mul_zero,sum_const_zero]

theorem joint_error (hq : 0 < q) (hf : 0 < f) (hr : r ∣ q)
    (hm : m.Coprime (q.lcm f)) (hN : 0 ≤ N) (a : ℤ) :
    |diffMean N (q.lcm f) (joint a q r f m)| ≤
      (r:ℝ) * (f * (((q.lcm f).divisors.card:ℝ) * 2)) := by
  rw [joint_expand a hr hm]
  refine diff_bound _ _ _ _ _ (by positivity) (weight_bound r) fun i hi ↦ ?_
  refine diff_bound _ _ _ _ _ (by positivity) (weight_bound f) fun j hj ↦ ?_
  have hd := Nat.lcm_dvd (((Nat.dvd_of_mem_divisors hi).trans hr).trans
    (Nat.dvd_lcm_left q f)) ((Nat.dvd_of_mem_divisors hj).trans (Nat.dvd_lcm_right q f))
  exact unit_error a (Nat.lcm_pos hq hf) hd (hm.of_dvd_right hd) hN

theorem rr (hq : 0 < q) (hf : 0 < f) (hr : r ∣ q)
    (ha : q.Coprime a.natAbs) (hb : f.Coprime a.natAbs) (hm : m.Coprime q) (hN : 0 ≤ N) :
    |(∑ n ∈ box N, joint a q r f m n) - N * target q r f| ≤
      (r:ℝ) * (f * (((q.lcm f).divisors.card:ℝ) * 2)) := by
  rw [← joint_avg hq hf hr ha hb hm]
  by_cases hu : m.Coprime f
  · exact joint_error hq hf hr ((cop_lcm ..).mpr ⟨hm,hu⟩) hN a
  simp only [avg,joint_zero _ _ _ hu,sum_const_zero,zero_div,mul_zero,sub_zero,abs_zero]
  positivity

end
end
end ConductorCutoffs.Signs
