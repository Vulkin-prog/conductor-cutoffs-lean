module

public import ConductorCutoffs.HarmonicMoments
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! # Removing an entire primary component

If p has valuation v in s, removing its full power multiplies the
inverse divisor weight by (v+1)^a. For a ≥ 2 this pays for 2^a v.
Summing with log p gives a useful lower estimate for a convolution
with the von Mangoldt function.
-/

namespace ConductorCutoffs.Grids
open Finset Real
open scoped ArithmeticFunction.vonMangoldt

@[expose] public section
noncomputable section

variable {a s v p : ℕ}

def discount (a s : ℕ) := (divisorCount s ^ a)⁻¹

theorem discount_nonneg (a s : ℕ) : 0 ≤ discount a s :=
  inv_nonneg.mpr (pow_nonneg (divisorCount_nn _) _)

theorem discount_le (a : ℕ) (hs : 0 < s) : discount a s ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (divisorCount_one_le hs))

theorem primary_gain (ha : 2 ≤ a) (hv : 0 < v) :
    (2:ℝ)^a * v ≤ ((v:ℝ)+1)^a := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ha
  have hh : (1:ℝ) ≤ v := Nat.one_le_cast.mpr hv
  rw [pow_add, pow_add, mul_right_comm]
  exact mul_le_mul (by nlinarith [sq_nonneg ((v:ℝ)-1)])
    (pow_le_pow_left₀ (by norm_num) (by linarith) _) (by positivity) (by positivity)

def fullPower (s p : ℕ) := p ^ s.factorization p

theorem vpos (hp : p ∈ s.primeFactors) : 0 < s.factorization p :=
  (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
    (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)

theorem full_inj (s : ℕ) : Set.InjOn (fullPower s) ↑s.primeFactors := by
  intro p hp r hr he
  have hn := Nat.prime_of_mem_primeFactors hp
  have hm := Nat.prime_of_mem_primeFactors hr
  have hd : p ∣ fullPower s r := he ▸ (dvd_pow_self p (vpos hp).ne' : p ∣ fullPower s p)
  exact (Nat.dvd_prime hm).mp (hn.dvd_of_dvd_pow hd) |>.resolve_left hn.ne_one

theorem count_full (hp : p ∈ s.primeFactors) :
    divisorCount s = ((s.factorization p : ℝ)+1) * divisorCount (s / fullPower s p) := by
  have h := Nat.prime_of_mem_primeFactors hp
  have hh := (Nat.coprime_ordCompl h (Nat.mem_primeFactors.mp hp).2.2).pow_left
    (s.factorization p)
  have he := hh.card_divisors_mul
  rw [Nat.ordProj_mul_ordCompl_eq_self,Nat.divisors_prime_pow h,card_map,card_range] at he
  unfold divisorCount fullPower
  exact_mod_cast he

theorem discount_full (ha : 2 ≤ a) (hp : p ∈ s.primeFactors) :
    2^a * (s.factorization p:ℝ) * discount a s ≤ discount a (s / fullPower s p) := by
  refine (mul_le_mul_of_nonneg_right (primary_gain ha (vpos hp)) (discount_nonneg ..)).trans_eq ?_
  unfold discount
  rw [count_full hp,mul_pow, mul_inv,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

theorem log_factorization (hs : 0 < s) :
    log s = ∑ p ∈ s.primeFactors, (s.factorization p:ℝ) * log p := by
  have he : (s:ℝ) = ∏ p ∈ s.primeFactors, (p:ℝ) ^ s.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hs.ne'
  calc
    _ = log (∏ p ∈ s.primeFactors, (p:ℝ) ^ s.factorization p) := congrArg log he
    _ = _ := by
      rw [log_prod (f := fun p : ℕ ↦ (p:ℝ) ^ s.factorization p) (fun p hp ↦ pow_ne_zero _
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero : (p:ℝ) ≠ 0))]
      exact sum_congr rfl fun _ _ ↦ log_pow ..

theorem removal (ha : 2 ≤ a) (hs : 0 < s) :
    2^a * log s * discount a s ≤
      ∑ t ∈ s.divisors, Λ t * discount a (s/t) := by
  rw [log_factorization hs,mul_sum,sum_mul]
  refine sum_le_sum_of_injOn (fullPower s) (full_inj s)
    (image_subset_iff.mpr fun p _ ↦ Nat.mem_divisors.mpr ⟨Nat.ordProj_dvd s p,hs.ne'⟩) ?_
    (fun _ _ _ ↦ mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (discount_nonneg ..))
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  rw [show Λ (fullPower s p) = log p from
    (ArithmeticFunction.vonMangoldt_apply_pow (vpos hp).ne').trans
      (ArithmeticFunction.vonMangoldt_apply_prime h)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (discount_full ha hp)
    (log_nonneg (Nat.one_le_cast.mpr h.pos)))
  exact le_of_eq (by ring)

end
end
end ConductorCutoffs.Grids
