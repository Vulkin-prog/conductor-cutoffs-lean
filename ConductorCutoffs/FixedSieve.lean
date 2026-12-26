module

public import ConductorCutoffs.CofactorAverage
public import ConductorCutoffs.PrimitiveWeight

/-! # The common-interval inequality before decomposition into tree nodes -/

namespace ConductorCutoffs.Sieve
open Finset FreeNumerator FreeNumerator.Conduct
open scoped Classical

@[expose] public section
noncomputable section

variable {W Z w : ℕ → ℝ} {Y X R Q N B : ℝ} {g f n : ℕ}

theorem diagonal_price (hW : Weight W) (hZ : Tilt Z) (hn : n ∈ box N) (X : ℝ) :
    ∑ g ∈ upto (2*X) with Squarefree g ∧ g ∣ n, divisorPrice W Z g ≤ D₂ N W Z := by
  refine le_trans ?_ (D₂At_le (box_upto _ hn) W Z)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ hg _ ↦ price_nn hW hZ
    (Nat.pos_of_mem_divisors (mem_filter.mp hg).1))
  intro g hg
  obtain ⟨_,hs,hd⟩ := mem_filter.mp hg
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,(pos_box hn).ne'⟩,hs⟩

theorem norm_price (hW : Weight W) (hZ : Tilt Z) (X N : ℝ) (β : ℕ → ℂ) :
    ∑ g ∈ upto (2*X) with Squarefree g, divisorPrice W Z g * l2 (box N) (sieved β g)^2 ≤
      D₂ N W Z * l2 (box N) β^2 := by
  simp_rw [l2_sq,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun n hn ↦ ?_
  have he (g : ℕ) : divisorPrice W Z g * ‖sieved β g n‖^2 =
      if g ∣ n then divisorPrice W Z g * ‖β n‖^2 else 0 := by
    unfold sieved
    split <;> simp
  simp_rw [he]
  rw [← sum_filter,filter_filter,← sum_mul]
  exact mul_le_mul_of_nonneg_right (diagonal_price hW hZ hn X) (sq_nonneg _)

def commonCost (X Q R B : ℝ) (W Z : ℕ → ℝ) (N : ℝ) :=
  (2*Q/R) * D₁ X W Z * B * D₂ N W Z

theorem commonCost_nn (hW : Weight W) (hZ : Tilt Z) (hq : 0 ≤ Q) (hr : 0 ≤ R)
    (hb : 0 ≤ B) (X N : ℝ) : 0 ≤ commonCost X Q R B W Z N :=
  mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (D₁_nonneg _ hW hZ)) hb)
    (D₂_nonneg ..)

theorem weighted_primitive_sum (hW : Weight W) (hZ : Tilt Z) (hb : 0 ≤ B)
    (hb' : PrimitiveBound N R B w) (β : ℕ → ℂ) (X : ℝ) :
    ∑ f ∈ box R, w f * (∑ g ∈ upto (2*X) with Squarefree g,
      divisorPrice W Z g * primitiveSq (sieved β g) (box N) f) ≤
      B * (D₂ N W Z * l2 (box N) β^2) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_price hW hZ X N β) hb)
  rw [mul_sum]
  refine sum_le_sum fun g hg ↦ ?_
  simp_rw [mul_left_comm (w _) (divisorPrice W Z g),← mul_sum,
    mul_left_comm B (divisorPrice W Z g)]
  exact mul_le_mul_of_nonneg_left (hb' _) (price_nn hW hZ (upto_pos (mem_filter.mp hg).1))

def fixed (Q R N : ℝ) (W w : ℕ → ℝ) (β : ℕ → ℂ) :=
  ∑ q ∈ box Q, ∑ f ∈ box R with f ∣ q, w f * (W (q/f) * packetSq β (box N) f q)

theorem fixed_sieve (hW : Weight W) (hZ : Tilt Z)
    (hq : 0 ≤ Q) (hx : Q ≤ X) (hr : 0 < R)
    (hw : ∀ f ∈ box R, 0 ≤ w f) (hb : 0 ≤ B) (hb' : PrimitiveBound N R B w)
    (β : ℕ → ℂ) :
    fixed Q R N W w β ≤ commonCost X Q R B W Z N * l2 (box N) β^2 := by
  let c := (2*Q/R) * D₁ X W Z
  have hc : 0 ≤ c := mul_nonneg (by positivity) (D₁_nonneg _ hW hZ)
  rw [fixed,commonCost,mul_assoc _ (D₂ ..),mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weighted_primitive_sum hW hZ hb hb' β X) hc)
  conv_lhs => simp only [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun f hf ↦ ?_
  rw [← sum_filter,← mul_sum,mul_left_comm c (w f)]
  exact mul_le_mul_of_nonneg_left (averaged_conductor hW hZ hq hx hr hf β (box N)) (hw f hf)

end
end
end ConductorCutoffs.Sieve
