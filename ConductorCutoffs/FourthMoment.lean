module

public import ConductorCutoffs.FourFactors
public import ConductorCutoffs.DivisorSeries
public import ConductorCutoffs.Fibers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The uniform fourth moments in Theorem 9.1

The shorter Dirichlet series at exponent 5/4 is obtained by grouping
ordered quadruples by their lcm. This removes the Euler product step.
-/

namespace ConductorCutoffs
open Real Finset

@[expose] public section
noncomputable section

variable {K : ℝ} {d : Quad}

theorem reduce_fourth {c n V : ℝ} (hc : 0 ≤ c) (hn : 0 < n) (hk : 0 ≤ K) (hnv : n ≤ V)
    (he : (c*n)^4 ≤ K^4 * V) : c * (√V)⁻¹ ≤ K / n ^ (5/4 : ℝ) := by
  have hv := hn.trans_le hnv
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
  rw [mul_pow, mul_pow, ← rpow_mul_natCast hn.le,
    show (5/4 : ℝ) * (4 : ℕ) = (↑(5 : ℕ) : ℝ) by norm_num, rpow_natCast,
    show (√V)^4 = V^2 by rw [show 4 = 2*2 by rfl, pow_mul, sq_sqrt hv.le]]
  calc
    _ = (c*n)^4 * n := by ring
    _ ≤ (K^4 * V) * V := mul_le_mul he hnv hn.le (by positivity)
    _ = _ := by ring

theorem tuple_contribution (hk : 0 ≤ K) (T : Finset ℕ) (h : ∀ i, 0 < d i) :
    ((T.filter fun A ↦ d ∈ tuples K A).card : ℝ) * (√(volume d : ℝ))⁻¹ ≤
      K / (modulus d : ℝ) ^ (5/4 : ℝ) := by
  have hn := modulus_pos h
  apply reduce_fourth (Nat.cast_nonneg _) (by positivity) hk (Nat.cast_le.mpr (modulus_le h))
  have he := prod_le_prod₀ (s := (univ : Finset (Fin 4)))
    (fun _ _ ↦ by positivity) (fun i _ ↦ tuple_occurrences hk T h i)
  rw [prod_const, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at he
  rw [volume, Nat.cast_prod]
  exact he

theorem shortWeight_fourth (hk : 0 ≤ K) (T : Finset ℕ) :
    ∑ A ∈ T, shortWeight K A ^ 4 ≤ K * seriesMass (5/4) := by
  let S := T.biUnion (tuples K)
  have hp (x : Quad) (hx : x ∈ S) : ∀ i, 0 < x i := by
    obtain ⟨_,_,hd⟩ := mem_biUnion.mp hx
    exact tuples_positive hd
  simp_rw [expand_four]
  rw [sum_by_membership]
  refine le_trans (sum_le_sum (s := S) fun x hx ↦ tuple_contribution hk T (hp x hx)) ?_
  have hb (n) (hn : n ∈ S.image modulus) :
      ((S.filter fun x ↦ modulus x = n).card : ℝ) ≤ divisorCount n ^ 4 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    exact modulus_fiber S (modulus_pos (hp x hx))
  refine le_trans (sum_by_fibers_le S (S.image modulus) modulus
    (fun n ↦ K / (n : ℝ) ^ (5/4 : ℝ)) (fun _ h ↦ mem_image_of_mem _ h)
    (fun _ _ ↦ by positivity) _ hb) ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (seriesMass_bound (by norm_num : (1 : ℝ) < 5/4) (S.image modulus)) hk)
  rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- An elementary convexity inequality with its sharp constant. -/
theorem sum_pow_four_le (a b : ℝ) : (a+b)^4 ≤ 8*(a^4+b^4) := by
  have h1 : (a+b)^2 ≤ 2*(a^2+b^2) := by linarith [sq_nonneg (a-b)]
  have h2 := pow_le_pow_left₀ (sq_nonneg (a+b)) h1 2
  linarith [sq_nonneg (a^2-b^2)]

def fourthConstant := 8 * (16 * seriesMass (5/4) ^ 2 + seriesMass (3/2) ^ 2)

theorem fourthConstant_nonneg : 0 ≤ fourthConstant := by
  unfold fourthConstant
  positivity

private theorem product_four {f : ℕ → ℝ} {c C : ℝ} {T U : Finset ℕ}
    (ht : ∑ i ∈ T, f i ^ 4 ≤ C) (hu : ∑ j ∈ U, f j ^ 4 ≤ C) :
    ∑ i ∈ T, ∑ j ∈ U, (c * f i * f j)^4 ≤ c^4 * C^2 := by
  have hp : (0 : ℝ) ≤ ∑ j ∈ U, f j ^ 4 := sum_nonneg fun _ _ ↦ by positivity
  simp only [mul_pow, ← mul_sum, ← sum_mul]
  rw [sq C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul ht hu hp (hp.trans hu)) (by positivity)

/-- Equation (box-fourth) on arbitrary finite ranges, with an absolute constant. -/
theorem pairCost_fourth (hk : 0 ≤ K) (T U : Finset ℕ) :
    ∑ A ∈ T, ∑ B ∈ U, pairCost K A B ^ 4 ≤ fourthConstant * K ^ 6 := by
  unfold pairCost
  refine le_trans (sum_le_sum fun A _ ↦ sum_le_sum fun B _ ↦ sum_pow_four_le _ _) ?_
  simp only [← mul_sum, sum_add_distrib]
  have h1 := product_four (c := 2*K) (shortWeight_fourth hk T) (shortWeight_fourth hk U)
  have h2 := product_four (c := K ^ (3/2 : ℝ)) (tailWeight_fourth T) (tailWeight_fourth U)
  rw [← rpow_mul_natCast hk, show (3/2 : ℝ) * (4 : ℕ) = (↑(6 : ℕ) : ℝ) by norm_num,
    rpow_natCast] at h2
  unfold fourthConstant
  exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num : (0 : ℝ) ≤ 8)).trans_eq (by ring)

end
end
end ConductorCutoffs
