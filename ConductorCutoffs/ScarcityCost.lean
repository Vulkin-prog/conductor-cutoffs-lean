module

public import ConductorCutoffs.EulerLemma

/-! # Direct Euler bound for the large-prime multiplicity on a dyadic block -/

namespace ConductorCutoffs.Scarcity
open Real Finset Filter
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Euler Primes Sieve FreeNumerator
variable {ι : Type*} [Fintype ι] {y v X Q h ε δ : ℝ} {n p : ℕ}

def count (y : ℝ) (n : ℕ) := ∑ p ∈ large n y, (n.factorization p:ℝ)

def base (y v : ℝ) (p : ℕ) := if y < p then v else 1

def tilt (y v : ℝ) := extend (base y v)

theorem tilt_pos (y : ℝ) (hv : 0 < v) : Tilt (tilt y v) :=
  extend_tilt fun _ _ ↦ by unfold base; split <;> positivity

theorem tilt_eq (y : ℝ) (hv : 0 < v) (n : ℕ) :
    tilt y v n = exp (log v * count y n) := by
  rw [tilt,extend_eq,count,Finset.mul_sum,exp_sum,large,prod_filter]
  refine prod_congr rfl fun p _ ↦ ?_
  unfold base
  split
  · rw [mul_comm,exp_natCast_mul,exp_log hv]
  · rw [one_pow]

theorem local_bound (hv : 1 ≤ v) (hy : 2*v ≤ y) (hp : p.Prime) (k : ℕ) :
    ∑ i ∈ range (k+1), tilt y v (p^i)/(↑(p^i):ℝ) ≤ exp (4*v/p) := by
  have hn : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h := zero_lt_one.trans_le hv
  have ht := tilt_pos y h
  have hl : tilt y v p ≤ v ∧ tilt y v p / p ≤ 3/4 := by
    rw [tilt,extend_prime _ hp,base,div_le_iff₀ (by linarith : 0 < (p:ℝ))]
    split <;> constructor <;> linarith
  have hu := ht.pos hp.pos
  simp_rw [tilt_pow ht hp.pos,Nat.cast_pow,← div_pow]
  refine (finite_geom (by positivity) hl.2 _).trans (le_trans ?_ (add_one_le_exp _))
  rw [add_comm,← mul_div_assoc]
  exact add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl.1 (by norm_num)) (Nat.cast_nonneg p)) _

theorem mean_cost (hv : 1 ≤ v) (hy : 2*v ≤ y) (X : ℝ) :
    ∑ n ∈ upto X, tilt y v n / n ≤ exp (4*v*harmonic X) := by
  have ht := tilt_pos y (zero_lt_one.trans_le hv)
  rw [Primes.harmonic,Finset.mul_sum]
  refine finite_majorant (div_weight (weight_from_tilt ht))
    (by simp [ht.one]) (fun p _ ↦ by have := zero_lt_one.trans_le hv; positivity)
    (fun n hn ↦ ⟨upto_pos hn,?_⟩) (fun p _ hp k _ ↦ ?_)
  · intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (upto_pos hn)
      (Nat.dvd_of_mem_primeFactors hp)).trans (mem_Ioc.mp hn).2,Nat.prime_of_mem_primeFactors hp⟩
  · simpa only [← mul_div_assoc,mul_one] using local_bound hv hy hp k

theorem box_cost (hy : 2*v ≤ y) (hv : 1 ≤ v) (hq : 0 < Q) :
    ∑ n ∈ box Q, exp (log v * count y n) ≤ 2*Q * exp (4*v*harmonic (2*Q)) := by
  have ht := tilt_pos y (zero_lt_one.trans_le hv)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mean_cost hv hy (2*Q)) (by positivity))
  rw [mul_sum]
  refine le_trans (sum_le_sum (g := fun n ↦ 2*Q*(tilt y v n / n)) ?_)
    (sum_le_sum_of_subset_of_nonneg (show box Q ⊆ upto (2*Q) from fun _ h ↦ mem_Ioc.mpr ⟨pos_box h,(mem_Ioc.mp h).2⟩) (fun n hn _ ↦ by
      have := ht.pos (upto_pos hn)
      positivity))
  intro n hn
  have hp := pos_box hn
  have hh := ht.pos hp
  rw [← tilt_eq _ (zero_lt_one.trans_le hv),← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (le_box hq.le hn) hh.le

end
end
end ConductorCutoffs.Scarcity
