module

public import ConductorCutoffs.SieveWeights
public import Mathlib.Data.Nat.Factorization.Divisors
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! # Multiplicative extensions of local weights and submultiplicativity of divisor sums -/

namespace ConductorCutoffs.Euler
open Finset Filter Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open scoped Pointwise

/-- Completely multiplicative extension on the positive integers. -/
def extend (w : ℕ → ℝ) (n : ℕ) := n.factorization.prod (fun p e ↦ w p ^ e)

def divisors (f : ℕ → ℝ) (n : ℕ) := ∑ d ∈ n.divisors, f d

variable {a b p n : ℕ} {w f g : ℕ → ℝ}

theorem extend_eq (w : ℕ → ℝ) (n : ℕ) :
    extend w n = ∏ p ∈ n.primeFactors, w p ^ n.factorization p := by
  rw [extend,Finsupp.prod,Nat.support_factorization]

theorem extend_mul (w : ℕ → ℝ) (ha : 0 < a) (hb : 0 < b) :
    extend w (a*b) = extend w a * extend w b := by
  unfold extend
  rw [Nat.factorization_mul ha.ne' hb.ne']
  exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add ..)

theorem extend_prime (w : ℕ → ℝ) (hp : p.Prime) : extend w p = w p := by
  rw [extend,hp.factorization,Finsupp.prod_single_index (h := fun p e ↦ w p ^ e) (pow_zero _),pow_one]

theorem extend_one (w : ℕ → ℝ) : extend w 1 = 1 := by simp [extend_eq]

theorem extend_weight (h : ∀ p : ℕ, p.Prime → 0 ≤ w p) : Weight (extend w) := by
  refine ⟨fun {_} _ ↦ ?_,fun ha hb ↦ (extend_mul _ ha hb).le⟩
  rw [extend_eq]
  exact prod_nonneg fun p hp ↦ pow_nonneg (h _ (Nat.prime_of_mem_primeFactors hp)) _

theorem extend_tilt (h : ∀ p : ℕ, p.Prime → 0 < w p) : Tilt (extend w) := by
  refine ⟨fun {_} _ ↦ ?_,fun ha hb ↦ extend_mul _ ha hb⟩
  rw [extend_eq]
  exact prod_pos fun p hp ↦ pow_pos (h _ (Nat.prime_of_mem_primeFactors hp)) _

theorem weight_from_tilt (h : Tilt w) : Weight w :=
  ⟨fun ha ↦ (h.pos ha).le,fun ha hb ↦ (h.mul ha hb).le⟩

theorem inv_tilt (h : Tilt w) : Tilt (fun n ↦ (w n)⁻¹) :=
  ⟨fun ha ↦ inv_pos.mpr (h.pos ha),fun ha hb ↦ by rw [h.mul ha hb,mul_inv]⟩

theorem tilt_pow (h : Tilt w) (hp : 0 < p) (e : ℕ) : w (p^e) = w p ^ e := by
  induction e with
  | zero => simp [h.one]
  | succ k ih => rw [pow_succ,h.mul (pow_pos hp _) hp,ih,pow_succ]

theorem div_weight (h : Weight w) : Weight (fun n ↦ w n/n) := by
  refine ⟨fun h₀ ↦ div_nonneg (h.nn h₀) (by positivity),fun ha hb ↦ ?_⟩
  rw [Nat.cast_mul,div_mul_div_comm]
  exact div_le_div_of_nonneg_right (h.sub ha hb) (by positivity)

theorem divisors_weight (h : Weight f) : Weight (divisors f) := by
  refine ⟨fun _ ↦ sum_nonneg fun _ hd ↦ h.nn (Nat.pos_of_mem_divisors hd),fun {a b} ha hb ↦ ?_⟩
  rw [divisors,divisors,divisors,Nat.divisors_mul,Finset.mul_def]
  refine le_trans (sum_image_le_of_nonneg ?_) ?_
  · intro d hd
    rw [← Finset.mul_def,← Nat.divisors_mul] at hd
    exact h.nn (Nat.pos_of_mem_divisors hd)
  · rw [sum_product,sum_mul]
    refine sum_le_sum fun d hd ↦ ?_
    rw [mul_sum]
    exact sum_le_sum fun e he ↦ h.sub (Nat.pos_of_mem_divisors hd) (Nat.pos_of_mem_divisors he)

theorem divisors_one (f : ℕ → ℝ) : divisors f 1 = f 1 := by simp [divisors]

theorem divisors_local (hp : p.Prime) (e : ℕ) (f : ℕ → ℝ) :
    divisors f (p^e) = ∑ i ∈ range (e+1), f (p^i) := Nat.sum_divisors_prime_pow hp

end
end
end ConductorCutoffs.Euler
