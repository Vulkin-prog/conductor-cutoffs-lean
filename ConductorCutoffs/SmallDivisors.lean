module

public import ConductorCutoffs.HarmonicMoments

/-! # A stronger little-divisor inequality for §3

A maximal small divisor can absorb one further prime at a cost of two.
This uses up at least one unit of the power budget, leaving the last
factor small. Only k-th moments of the divisor count are needed.
-/

namespace ConductorCutoffs
open Finset

@[expose] public section
noncomputable section

def little (f k : ℕ) := f.divisors.filter fun d ↦ d ^ k ≤ f

variable {f t k j : ℕ}

theorem mem_little_iff (hf : 0 < f) (d k : ℕ) :
    d ∈ little f k ↔ d ∣ f ∧ d ^ k ≤ f := by
  simp [little,Nat.mem_divisors,hf.ne']

theorem little_one (hf : 0 < f) (k : ℕ) : 1 ∈ little f k :=
  (mem_little_iff hf ..).mpr ⟨one_dvd _,by rw [one_pow]; exact hf⟩

theorem divisorCount_prime {p : ℕ} (h : Nat.Prime p) : divisorCount p = 2 := by
  rw [divisorCount,h.divisors,card_insert_of_notMem (by simpa using h.ne_one.symm)]
  simp

/-- Cover a divisor exceeding the threshold by a large factor with
small divisor count, times a complementary divisor. -/
theorem peel (hf : 0 < f) (ht : t ∣ f) (hh : f < t ^ k) :
    ∃ a b d : ℕ, t = a*b ∧ f < a^k ∧ d ∈ little f k ∧ divisorCount a ≤ 2 * divisorCount d := by
  let T := (little f k).filter (· ∣ t)
  obtain ⟨d,hd,hm⟩ := exists_max_image T id ⟨1, mem_filter.mpr ⟨little_one hf _,one_dvd _⟩⟩
  obtain ⟨hs,hdt⟩ := mem_filter.mp hd
  have hd0 := Nat.pos_of_mem_divisors (mem_filter.mp hs).1
  have hd1 := (mem_little_iff hf d k).mp hs
  obtain ⟨b,hb⟩ := hdt
  have hb1 : b ≠ 1 := by
    rintro rfl
    rw [hb,mul_one] at hh
    exact hh.not_ge hd1.2
  obtain ⟨p,hp,c,rfl⟩ := Nat.exists_prime_and_dvd hb1
  rw [← mul_assoc] at hb
  refine ⟨d*p,c,d,hb,?_,hs,(divisorCount_submul ..).trans ?_⟩
  · have hdt' : d*p ∣ t := ⟨c,hb⟩
    by_contra! h
    exact (lt_mul_of_one_lt_right hd0 hp.one_lt).not_ge
      (hm (d*p) (mem_filter.mpr ⟨(mem_little_iff hf ..).mpr ⟨hdt'.trans ht,h⟩,hdt'⟩))
  · rw [divisorCount_prime hp,mul_comm]

theorem power_budget {L : ℝ} (hf : 0 < f)
    (hL : ∀ d ∈ little f k, divisorCount d ≤ L) (ht : t ∣ f) (hj : t^k ≤ f^(j+1)) :
    divisorCount t ≤ (2*L)^j * L := by
  have hl := (divisorCount_one_le (by decide : 0 < 1)).trans (hL 1 (little_one hf _))
  induction j generalizing t with
  | zero =>
    rw [pow_one] at hj
    simpa using hL t ((mem_little_iff hf ..).mpr ⟨ht,hj⟩)
  | succ j ih =>
    by_cases h : t^k ≤ f
    · exact (hL t ((mem_little_iff hf ..).mpr ⟨ht,h⟩)).trans
        (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith)))
    obtain ⟨a,b,d,rfl,ha,hd,had⟩ := peel hf ht (lt_of_not_ge h)
    rw [mul_pow,pow_succ' f (j+1)] at hj
    have hb := Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ ha.le).trans hj) hf
    have hd' := had.trans (mul_le_mul_of_nonneg_left (hL d hd) (by norm_num))
    rw [pow_succ',mul_assoc]
    exact (divisorCount_submul ..).trans (mul_le_mul hd'
      (ih ((dvd_mul_left ..).trans ht) hb) (divisorCount_nn _) (by linarith))

/-- The factor 2 to the power k-1 and moment k suffice. -/
theorem little_divisor_strong (hf : 0 < f) (hk : 0 < k) :
    divisorCount f ≤ 2 ^ (k-1) * ∑ d ∈ little f k, divisorCount d ^ k := by
  obtain ⟨d,hd,hm⟩ := exists_max_image (little f k) divisorCount ⟨1,little_one hf k⟩
  have hb := power_budget (j := k-1) hf hm (dvd_refl f) (by rw [Nat.sub_add_cancel hk])
  rw [mul_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel hk] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (single_le_sum
    (f := fun a ↦ divisorCount a ^ k) (fun _ _ ↦ pow_nonneg (divisorCount_nn _) _) hd)
    (by positivity))

theorem little_divisor (hf : 0 < f) (hk : 0 < k) :
    divisorCount f ≤ 2 ^ k * ∑ d ∈ little f k, divisorCount d ^ (2*k-1) := by
  refine (little_divisor_strong hf hk).trans (mul_le_mul
    (pow_le_pow_right₀ (by norm_num) (Nat.sub_le ..))
    (sum_le_sum fun d hd ↦ pow_le_pow_right₀ (divisorCount_one_le
      (Nat.pos_of_mem_divisors (mem_filter.mp hd).1)) (by omega))
    (sum_nonneg fun _ _ ↦ pow_nonneg (divisorCount_nn _) _) (by positivity))

end
end
end ConductorCutoffs
