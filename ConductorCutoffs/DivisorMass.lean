module

public import ConductorCutoffs.ComparisonUpper
public import PrimeVariance.Count
import Mathlib.Analysis.PSeries

/-! # A single divisor weight for the three lower bounds

We use σ_{−1/2}. It has bounded average and controls both the
density of primitive characters and the error in the count of units.
The lower bound for primitive characters is inspired by the reciprocal
divisor argument of PrimeVariance.ConductorDensity. Here the prime
power estimate uses the quadratic term of a fourth power.
-/

namespace ConductorCutoffs.Examples
open Finset FreeNumerator PrimeVariance Real
open scoped Classical

@[expose] public section
noncomputable section

def mass (n : ℕ) := ∑ d ∈ n.divisors, (√(d:ℝ))⁻¹

variable {n m p : ℕ} {X : ℝ}

theorem mass_nn (n : ℕ) : 0 ≤ mass n := sum_nonneg fun _ _ ↦ by positivity

theorem mass_one : mass 1 = 1 := by simp [mass]

theorem mass_two : mass 2 ≤ 2 := by
  rw [mass,Nat.prime_two.divisors]
  norm_num
  have hh : (1:ℝ) ≤ √2 := by simp
  linarith [inv_le_one_of_one_le₀ hh]

theorem mass_mul (h : m.Coprime n) : mass (m*n) = mass m * mass n := by
  rw [mass,Nat.divisors_mul,Finset.mul_def,sum_image h.mul_injOn_divisors]
  simp only [sum_product,Nat.cast_mul,sqrt_mul (Nat.cast_nonneg _),mul_inv,
    mass,sum_mul,mul_sum]
  rw [sum_comm]

theorem mass_sub (m n : ℕ) : mass (m*n) ≤ mass m * mass n := by
  have he : (m*n).divisors =
      (m.divisors ×ˢ n.divisors).image (fun z ↦ z.1*z.2) := by
    ext d
    rw [Nat.mem_divisors,mem_image]
    constructor
    · rintro ⟨hd,h⟩
      obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hd
      exact ⟨(a,b),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha,left_ne_zero_of_mul h⟩,
        Nat.mem_divisors.mpr ⟨hb,right_ne_zero_of_mul h⟩⟩,rfl⟩
    · rintro ⟨⟨a,b⟩,h,rfl⟩
      obtain ⟨ha,hb⟩ := mem_product.mp h
      exact ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb),
        mul_ne_zero (Nat.mem_divisors.mp ha).2 (Nat.mem_divisors.mp hb).2⟩
  rw [mass,he]
  refine (sum_image_le_of_nonneg (fun _ _ ↦ by positivity)).trans_eq ?_
  simp only [sum_product,Nat.cast_mul,sqrt_mul (Nat.cast_nonneg _),mul_inv,
    mass,sum_mul,mul_sum]
  rw [sum_comm]

theorem mass_prime (hp : p.Prime) (n : ℕ) : 1 + (√(p:ℝ))⁻¹ ≤ mass (p^(n+1)) := by
  rw [mass,Nat.sum_divisors_prime_pow hp]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (range_mono (by omega : 2 ≤ n+1+1)) (fun _ _ _ ↦ by positivity))
  simp [sum_range_succ]

theorem prime_gain (hp : p.Prime) (n : ℕ) :
    1 + 6/(p:ℝ) ≤ mass (p^(n+1)) ^ 4 := by
  have hl := mass_prime hp n
  let t := (√(p:ℝ))⁻¹
  have ht : 0 ≤ t := by unfold t; positivity
  have hh : t^2 = (p:ℝ)⁻¹ := by unfold t; rw [inv_pow,sq_sqrt (Nat.cast_nonneg _)]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hl 4)
  rw [div_eq_mul_inv,← hh]
  change 1 + 6 * t^2 ≤ (1+t)^4
  linarith [show 0 ≤ t^3 by positivity,show 0 ≤ t^4 by positivity]

theorem unit_mass (n : ℕ) : (n:ℝ) ≤ n.totient * mass n^4 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n hp =>
    cases n with
    | zero => simp [mass_one]
    | succ k =>
      have hh : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hh' : (0:ℝ) < p := by linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (prime_gain hp k) (Nat.cast_nonneg _))
      rw [Nat.totient_prime_pow_succ hp,Nat.cast_mul,Nat.cast_sub hp.pos,Nat.cast_one,
        Nat.cast_pow,Nat.cast_pow,pow_succ,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      field_simp
      linarith
  | coprime a b _ _ h ha hb =>
    rw [Nat.totient_mul h,mass_mul h,mul_pow,Nat.cast_mul,Nat.cast_mul]
    exact (mul_le_mul ha hb (by positivity) (by positivity)).trans_eq (by ring)

theorem primitive_mass (n : ℕ) (hn : ¬2 ∣ n) : (n:ℝ) ≤ (phiStar n:ℝ) * mass n^4 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp at hn
  | prime_pow p n hp =>
    cases n with
    | zero => simp [mass_one]
    | succ k =>
      have hne : p ≠ 2 := fun h ↦ hn (h ▸ dvd_pow_self p (Nat.succ_ne_zero _))
      have hh : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
      have hh' : (0:ℝ) < p := by linarith
      have he : (p:ℝ)^k * (p-2:ℝ) ≤ (phiStar (p^(k+1)):ℝ) := by
        cases k with
        | zero => simp [phiStar_prime hp]
        | succ k =>
          rw [phiStar_prime_pow hp]
          push_cast
          rw [pow_succ, mul_assoc]
          exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      refine le_trans ?_ (mul_le_mul he (prime_gain hp k) (by positivity)
        ((mul_nonneg (by positivity) (by linarith)).trans he))
      rw [Nat.cast_pow,pow_succ,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      field_simp
      linarith
  | coprime a b ha hb h ha' hb' =>
    have hu := ha' (fun he ↦ hn (he.trans (dvd_mul_right ..)))
    have hv := hb' (fun he ↦ hn (he.trans (dvd_mul_left ..)))
    rw [phiStar_multiplicative.map_mul_of_coprime h,Int.cast_mul,mass_mul h,mul_pow,Nat.cast_mul]
    exact (mul_le_mul hu hv (by positivity) ((Nat.cast_nonneg _).trans hu)).trans_eq (by ring)

end
end
end ConductorCutoffs.Examples
