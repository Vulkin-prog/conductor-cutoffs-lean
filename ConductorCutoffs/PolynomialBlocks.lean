module

public import ConductorCutoffs.RestrictedRegions
public import ConductorCutoffs.ComparisonUpper

/-! # Proposition 9.4 for arbitrary conductor sets and monotone regions -/

namespace ConductorCutoffs.Restricted
open Finset FreeNumerator FreeNumerator.Conduct Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {X Z M N F D Q K H : ℝ} {e : ℕ} {A : Set ℕ} {B : Finset ℕ}
    {z : Data} {u : Region}

theorem poly_bound (p : Logs X Z) (b : Parameters X M N Q F D)
    (hz : z.Ok M N Q) (hu : u.Ok M N Q)
    (hb : B ⊆ box Q) (hk : K ≤ Z) (hs : sparse A B Q K)
    (hd : divNorm N z.β ≤ Z^e * N) :
    Q/X^2 * (∑ q ∈ B, ‖Tsum A z u F D q‖^2) ≤
      Z^(2+layerLoss e) * (2 * target X N F D + 1/M) := by
  have hq := b.qp
  have hx := b.xp
  refine (normalize b hb A z u).trans ((div_le_div_of_nonneg_right
    (mean_region p b hz hu hb hk hs hd) (by positivity)).trans_eq ?_)
  rw [bound]
  field_simp

def allowance (K H X : ℝ) := max 1 (max K H) * logarithm X

theorem allowance_ge (hx : 1 ≤ X) (K H : ℝ) :
    Logs X (allowance K H X) ∧ logarithm X ≤ allowance K H X ∧
      K ≤ allowance K H X ∧ H ≤ allowance K H X := by
  have h := log_allowance hx
  have he : logarithm X ≤ allowance K H X :=
    le_mul_of_one_le_left h.pos.le (le_max_left ..)
  have ht : max K H ≤ allowance K H X :=
    (le_max_right ..).trans (le_mul_of_one_le_right
      (zero_le_one.trans (le_max_left ..)) h.one)
  exact ⟨⟨hx,h.big.trans he,h.log.trans he⟩,he,(le_max_left ..).trans ht,(le_max_right ..).trans ht⟩

/-- Proposition 9.4. The dyadic ratio condition may be imposed on the
moduli or on the retained conductors. The bound is uniform in the sets,
lengths, cutoffs, coefficients and monotone regions. -/
theorem polynomial_blocks (b : Parameters X M N Q F D)
    (hz : z.Ok M N Q) (hu : u.Ok M N Q)
    (hb : B ⊆ box Q) (hs : sparse A B Q K)
    (hd : divNorm N z.β ≤ H * logarithm X ^ e * N) :
    Q/X^2 * (∑ q ∈ B, ‖Tsum A z u F D q‖^2) ≤
      allowance K H X ^ (2 + layerLoss (e+1)) * (2 * target X N F D + 1/M) := by
  obtain ⟨p,he,hk,hh⟩ := allowance_ge b.xone K H
  refine poly_bound p b hz hu hb hk hs (hd.trans ?_)
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (mul_le_mul hh (pow_le_pow_left₀
    (log_allowance b.xone).pos.le he _) (pow_nonneg (log_allowance b.xone).pos.le _) p.pos.le)
    b.np.le

theorem bounded_input (p : Logs X Z) (hn : 0 ≤ N) (hx : N ≤ X)
    {β : ℕ → ℂ} (hβ : ∀ n ∈ box N, ‖β n‖ ≤ 1) :
    divNorm N β ≤ 2 * Z^2 * N := by
  have hp := p.xp
  have hs : box N ⊆ upto (2*X) := by
    intro n h
    exact (mem_upto (by positivity)).mpr ⟨pos_box h,(le_box hn h).trans (by linarith)⟩
  have hh := harm_upto p hs 1
  calc
    _ ≤ (2*N) * ∑ n ∈ box N, harmonicTerm 1 n := by
      rw [mul_sum]
      refine sum_le_sum fun n h ↦ ?_
      refine (mul_le_of_le_one_right (divisorCount_nn _) (pow_le_one₀ (norm_nonneg _)
        (hβ n h))).trans ?_
      rw [harmonicTerm,pow_one,← mul_div_assoc,le_div_iff₀ (by have := pos_box h; positivity),
        mul_comm (divisorCount _)]
      exact mul_le_mul_of_nonneg_right (le_box hn h) (divisorCount_nn _)
    _ ≤ (2*N) * Z^2 := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

/-- A direct specialization covering signs, with no divisor norm to check. -/
theorem bounded_blocks (b : Parameters X M N Q F D)
    (hz : z.Ok M N Q) (hu : u.Ok M N Q)
    (hb : B ⊆ box Q) (hs : sparse A B Q K)
    (hβ : ∀ n ∈ box N, ‖z.β n‖ ≤ 1) :
    Q/X^2 * (∑ q ∈ B, ‖Tsum A z u F D q‖^2) ≤
      allowance K 2 X ^ (2 + layerLoss 3) * (2 * target X N F D + 1/M) :=
  polynomial_blocks b hz hu hb hs (bounded_input (log_allowance b.xone) b.np.le b.nx hβ)

end
end
end ConductorCutoffs.Restricted
