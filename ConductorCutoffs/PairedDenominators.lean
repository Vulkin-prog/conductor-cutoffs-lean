module

public import ConductorCutoffs.AdditiveBlocks

/-! # Pairing the odd denominators with their doubles -/

namespace ConductorCutoffs.Examples
open Finset
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

def odds (q : ℕ) := q.divisors.filter (fun r ↦ ¬2 ∣ r)

/-- Signed packets at r and 2r. -/
def pairs (q d : ℕ) := ∑ r ∈ odds q,
  ((if d = r then (r.totient:ℂ) else 0) - (if d = 2*r then (r.totient:ℂ) else 0))

variable {q d e : ℕ} {z : ℤ}

theorem pairs_sum (q : ℕ) (S : Finset ℕ) :
    ∑ d ∈ S, pairs q d = ∑ r ∈ odds q,
      ((if r ∈ S then (r.totient:ℂ) else 0) - (if 2*r ∈ S then (r.totient:ℂ) else 0)) := by
  unfold pairs
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ by rw [sum_sub_distrib,sum_ite_eq',sum_ite_eq']

theorem pairs_cumulative (hq : 0 < q) (he : e ∣ q) :
    ∑ d ∈ e.divisors, pairs q d = if ¬2 ∣ e then (e:ℂ) else 0 := by
  have hp := Nat.pos_of_dvd_of_pos he hq
  rw [pairs_sum]
  by_cases ht : 2 ∣ e
  · rw [ite_eq_right (not_not.mpr ht)]
    refine sum_eq_zero fun r hr ↦ ?_
    have hh := Nat.prime_two.coprime_iff_not_dvd.mpr (mem_filter.mp hr).2
    have hu : 2*r ∣ e ↔ r ∣ e :=
      ⟨fun h ↦ (dvd_mul_left r 2).trans h,hh.mul_dvd_of_dvd_of_dvd ht⟩
    simp [Nat.mem_divisors,hu]
  rw [ite_eq_left ht]
  have hs : e.divisors ⊆ odds q := by
    intro r hr
    have hd := Nat.dvd_of_mem_divisors hr
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd.trans he,hq.ne'⟩,fun h ↦ ht (h.trans hd)⟩
  have hu (r : ℕ) : 2*r ∉ e.divisors := fun h ↦ ht
    ((dvd_mul_right 2 _).trans (Nat.dvd_of_mem_divisors h))
  simp only [hu,ite_false,sub_zero]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,← Nat.cast_sum,Nat.sum_totient]

theorem paired (hq : 0 < q) (hz : ∀ e : ℕ, e ∣ q → ((e:ℤ) ∣ z ↔ ¬2 ∣ e))
    (hd : d ∣ q) : addBlock q z d = pairs q d := by
  refine divisor_profile hq (a := addBlock q z) (b := pairs q) ?_ d hd
  intro e he
  simp only [add_cumulative hq he,pairs_cumulative hq he,hz e he]

def window (q : ℕ) (D : ℝ) :=
  (odds q).filter (fun r : ℕ ↦ D < 2*(r:ℝ) ∧ (r:ℝ) ≤ D)

theorem low_pairs (hq : 0 < q) (ht : 2 ∣ q) (D : ℝ) :
    ∑ d ∈ q.divisors with (↑(d:ℕ):ℝ) ≤ D, pairs q d =
      ∑ r ∈ window q D, (r.totient:ℂ) := by
  rw [pairs_sum,window,sum_filter]
  refine sum_congr rfl fun r hr ↦ ?_
  obtain ⟨hr,ho⟩ := mem_filter.mp hr
  have hd := Nat.dvd_of_mem_divisors hr
  have hm := Nat.mem_divisors.mpr ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr ho
    ).mul_dvd_of_dvd_of_dvd ht hd,hq.ne'⟩
  simp only [mem_filter,hr,hm,true_and,Nat.cast_mul,Nat.cast_ofNat]
  split_ifs <;> grind

theorem high_pairs (hq : 0 < q) (ht : 2 ∣ q)
    (hz : ∀ e : ℕ, e ∣ q → ((e:ℤ) ∣ z ↔ ¬2 ∣ e)) (D : ℝ) :
    ∑ k ∈ range q with D < (reducedDen q k : ℝ), additiveTerm q z k =
      -(∑ r ∈ window q D, (r.totient:ℂ)) := by
  rw [← add_above hq,← low_pairs hq ht]
  have hh := sum_filter_add_sum_filter_not q.divisors (fun d : ℕ ↦ D < (d:ℝ)) (pairs q)
  simp only [not_lt,pairs_cumulative hq (dvd_refl q),ht,not_true_eq_false,ite_false] at hh
  refine Eq.trans ?_ (eq_neg_of_add_eq_zero_left hh)
  exact sum_congr rfl fun _ hd ↦ paired hq hz (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)

end
end
end ConductorCutoffs.Examples
