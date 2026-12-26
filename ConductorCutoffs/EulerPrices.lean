module

public import ConductorCutoffs.EulerBound

/-! # The two induction weights and their prime values -/

namespace ConductorCutoffs.Euler
open Finset Filter Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open FreeNumerator

def J (W : ℕ → ℝ) := divisors (fun d ↦ (W d)⁻¹)

def induced (A : ℕ → Prop) [DecidablePred A] (W v : ℕ → ℝ) (s : ℕ) :=
  if A s then W s * J W s ^ 2 * v s else 0

def factor (A : ℕ → Prop) [DecidablePred A] (W v Z : ℕ → ℝ) (s : ℕ) :=
  E (induced A W v) Z s / s

variable {W v Z : ℕ → ℝ} {a b p n : ℕ} {A : ℕ → Prop} [DecidablePred A]

theorem J_weight (hW : Tilt W) : Weight (J W) :=
  divisors_weight (weight_from_tilt (inv_tilt hW))

theorem J_one (hW : Tilt W) : J W 1 = 1 := by rw [J,divisors_one,hW.one,inv_one]

theorem J_ge (hW : Tilt W) (hn : 0 < n) : 1 ≤ J W n := by
  refine le_trans (J_one hW).ge ?_
  unfold J divisors
  exact sum_le_sum_of_subset_of_nonneg (by simp [Nat.mem_divisors,hn.ne'])
    (fun _ hd _ ↦ (inv_pos.mpr (hW.pos (Nat.pos_of_mem_divisors hd))).le)

theorem J_local (hW : Tilt W) (hp : p.Prime) (k : ℕ) :
    J W (p^k) = ∑ i ∈ range (k+1), (W p)⁻¹ ^ i := by
  rw [J,divisors_local hp]
  simp only [tilt_pow hW hp.pos,inv_pow]

theorem J_prime (hW : Tilt W) (hp : p.Prime) : J W p = 1+(W p)⁻¹ := by
  simpa [sum_range_succ] using J_local hW hp 1

theorem J_bound (hW : Tilt W) (hp : p.Prime) (h : 1 ≤ W p) (k : ℕ) :
    J W (p^k) ≤ k+1 := by
  rw [J_local hW hp]
  have hr := inv_pos.mpr (hW.pos hp.pos)
  refine le_trans (sum_le_sum fun i _ ↦ pow_le_one₀ hr.le ((inv_le_one₀ (hW.pos hp.pos)).mpr h)) ?_
  simp

theorem induced_weight (hd : ∀ {q d : ℕ}, 0 < q → A q → d ∣ q → A d)
    (hW : Tilt W) (hv : Tilt v) : Weight (induced A W v) := by
  have H := ((weight_from_tilt hW).mul ((J_weight hW).mul (J_weight hW))).mul (weight_from_tilt hv)
  unfold induced
  simp only [sq]
  exact restrict_weight A hd (fun h _ ↦ H.nn h) (fun ha hb _ ↦ H.sub ha hb)

theorem factor_weight (hd : ∀ {q d : ℕ}, 0 < q → A q → d ∣ q → A d)
    (hW : Tilt W) (hv : Tilt v) (hZ : Tilt Z) : Weight (factor A W v Z) :=
  div_weight (E_weight (induced_weight hd hW hv) hZ)

theorem factor_one (A : ℕ → Prop) [DecidablePred A] (hW : Tilt W) (hv : Tilt v) (Z : ℕ → ℝ) :
    factor A W v Z 1 ≤ 1 := by
  simp only [factor,E,induced,localCost,hW.one,hv.one,J_one hW,Nat.primeFactors_one,prod_empty,
    mul_one,Nat.cast_one,div_one,one_pow]
  split <;> norm_num

theorem prime_localCost (hp : p.Prime) {k : ℕ} (hk : 0 < k) (Z : ℕ → ℝ) :
    localCost Z (p^k) = 1+(Z p)⁻¹ := by
  rw [localCost,Nat.primeFactors_prime_pow hk.ne' hp,prod_singleton]

theorem factor_prime (hW : Tilt W) (hp : p.Prime) (v Z : ℕ → ℝ) (ha : A p) :
    factor A W v Z p = (W p + 2 + (W p)⁻¹)*v p*(1+(Z p)⁻¹)/p := by
  have hw := hW.pos hp.pos
  have he : localCost Z p = 1+(Z p)⁻¹ := by simpa using prime_localCost hp Nat.one_pos Z
  rw [factor,E,he,induced,ite_eq_left ha,J_prime hW hp]
  congr 3
  field_simp
  ring

end
end
end ConductorCutoffs.Euler
