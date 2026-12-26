module

public import ConductorCutoffs.BernoulliPrimes
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Recovering exact denominator blocks from cumulative sums -/

namespace ConductorCutoffs
open Finset

@[expose] public section
noncomputable section

/-- Two complex weights on divisors are equal if they give equal sums
over the divisors of e, for every e dividing q. -/
theorem divisor_profile {q : ℕ} (hq : 0 < q) {a b : ℕ → ℂ}
    (h : ∀ e : ℕ, e ∣ q → ∑ d ∈ e.divisors, a d = ∑ d ∈ e.divisors, b d)
    (d : ℕ) (hd : d ∣ q) : a d = b d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hd0 := Nat.pos_of_dvd_of_pos hd hq
    have hh := Nat.mem_divisors_self d hd0.ne'
    have he := h d hd
    rw [← sum_erase_add _ _ hh,← sum_erase_add _ b hh] at he
    have ht : ∑ u ∈ d.divisors.erase d, a u = ∑ u ∈ d.divisors.erase d, b u := by
      refine sum_congr rfl fun u hu ↦ ?_
      obtain ⟨hne,hm⟩ := mem_erase.mp hu
      exact ih u (lt_of_le_of_ne (Nat.divisor_le hm) hne) ((Nat.dvd_of_mem_divisors hm).trans hd)
    rw [ht] at he
    exact add_left_cancel he

/-- Sum over a set of exact blocks before or after grouping by the index function. -/
theorem sum_blocks {ι R : Type*} [AddCommMonoid R] (T : Finset ℕ) (S : Finset ι)
    (d : ι → ℕ) (g : ι → R) :
    ∑ e ∈ T, ∑ i ∈ S with d i = e, g i = ∑ i ∈ S with d i ∈ T, g i := by
  simp only [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_ite_eq _ _ (fun _ ↦ g i)

namespace PrimeLaw

def atom (q f d : ℕ) : ℝ :=
  ∑ S ∈ (extra q f).powerset with value f S = d, mass (extra q f) S

theorem atom_sum {e : ℕ} (he : 0 < e) (q f : ℕ) :
    ∑ d ∈ e.divisors, atom q f d = cumulative q f e := by
  unfold atom
  rw [sum_blocks]
  simp [cumulative,he.ne']

theorem atom_above {q f : ℕ} (hq : 0 < q) (hf : f ∣ q) (D : ℝ) :
    ∑ d ∈ q.divisors with D < (↑(d:ℕ):ℝ), atom q f d = above q f D := by
  unfold atom
  rw [sum_blocks]
  refine sum_congr (filter_congr fun S hs ↦ ?_) fun _ _ ↦ rfl
  rw [mem_filter,and_iff_right (Nat.mem_divisors.mpr
    ⟨value_dvd hq hf (mem_powerset.mp hs),hq.ne'⟩)]

theorem totient_prod (q : ℕ) :
    (q.totient:ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (p:ℝ)⁻¹) := by
  have he := congrArg (Rat.cast (K := ℝ)) (Nat.totient_eq_mul_prod_factors q)
  push_cast at he
  exact he

theorem ratio_identity {q e : ℕ} (hq : 0 < q) (he : e ∣ q) :
    (∏ p ∈ q.primeFactors \ e.primeFactors, (1 - (p:ℝ)⁻¹)) * (e.totient:ℝ) * q =
      (e:ℝ) * q.totient := by
  rw [totient_prod,totient_prod]
  have ht := prod_sdiff (f := fun p : ℕ ↦ 1 - (p:ℝ)⁻¹) (Nat.primeFactors_mono he hq.ne')
  rw [← ht]
  ring

theorem cumulative_weight {q f e : ℕ} (hq : 0 < q) (hf : 0 < f) (he : e ∣ q) :
    (cumulative q f e : ℂ) * (e.totient:ℂ) / q.totient =
      if f ∣ e then (e:ℂ)/q else 0 := by
  have ht := Nat.totient_pos.mpr hq
  rw [cumulative_eq hf (Nat.pos_of_dvd_of_pos he hq)]
  split
  · rw [div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast ratio_identity hq he
  · simp

end PrimeLaw

end
end
end ConductorCutoffs
