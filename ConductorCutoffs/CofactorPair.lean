module

public import ConductorCutoffs.GramCriterion

/-! # Two complementary factors on one rational ray -/

namespace ConductorCutoffs.Restricted
open Finset FreeNumerator FreeNumerator.Conduct Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {i j a b : ℕ} {S : Finset ℕ} {X Z L : ℝ} {s t : ℕ → ℕ}

theorem scale_left (ha : 0 < a) (hb : 0 < b) (h : (a:ℚ)/b = (i:ℚ)/j) :
    topPart i j * a.gcd b = a := by
  have he : topPart i j = topPart a b := by rw [topPart,topPart,h]
  rw [he,top_nat ha hb,Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]

theorem scale_right (ha : 0 < a) (hb : 0 < b) (h : (a:ℚ)/b = (i:ℚ)/j) :
    topPart j i * a.gcd b = b := by
  rw [Nat.gcd_comm]
  exact scale_left hb ha (by rw [← inv_div,h,inv_div])

theorem common_bound (p : Logs X Z) (hl : 0 ≤ L)
    {g : ℕ → ℕ} (hg : Set.InjOn g ↑S) (hs : ∀ k ∈ S, g k ∈ upto (2*X))
    (ha : 0 < a) (hc : ∀ k ∈ S, (a:ℝ) * g k ≤ L) :
    ∑ k ∈ S, tau 4 (g k) ≤ L/a * Z^16 := by
  have hm : S.image g ⊆ upto (2*X) := image_subset_iff.mpr hs
  have he := harm_upto p hm 4
  rw [sum_image hg] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ L/a))
  rw [mul_sum]
  refine sum_le_sum fun k hk ↦ ?_
  have hp := upto_pos (hs k hk)
  rw [harmonicTerm,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact hc k hk)) (tau_nn 4 _)

theorem weighted_pair (p : Logs X Z) (hl : 0 ≤ L)
    (hi : 0 < i) (hj : 0 < j) (hs : Set.InjOn s ↑S)
    (h : ∀ k ∈ S, 0 < s k ∧ 0 < t k ∧ (s k:ℝ) ≤ 2*X ∧
      (s k:ℝ) ≤ L ∧ (t k:ℝ) ≤ L ∧ (s k:ℚ)/t k = (i:ℚ)/j) :
    (∑ k ∈ S, tau 2 (s k) * tau 2 (t k))^2 ≤
      (L * Z^16)^2 * rate i j := by
  let a := topPart i j
  let b := topPart j i
  let g (k : ℕ) := (s k).gcd (t k)
  have ha : 0 < a := top_pos (by positivity) (by positivity)
  have hb : 0 < b := top_pos (by positivity) (by positivity)
  have he (k : ℕ) (hk : k ∈ S) : a * g k = s k ∧ b * g k = t k := by
    obtain ⟨hu,hv,_,_,_,hr⟩ := h k hk
    exact ⟨scale_left hu hv hr,scale_right hu hv hr⟩
  have hd : Set.InjOn g ↑S := fun k hk l hl' e ↦ hs hk hl'
    ((he k hk).1.symm.trans ((congrArg (a * ·) e).trans (he l hl').1))
  have hg (k : ℕ) (hk : k ∈ S) : g k ∈ upto (2*X) := by
    obtain ⟨hu,_,hx,_⟩ := h k hk
    have hp := p.xp
    exact (mem_upto (by positivity)).mpr ⟨Nat.gcd_pos_of_pos_left _ hu,
      (Nat.cast_le.mpr (Nat.le_of_dvd hu (Nat.gcd_dvd_left ..))).trans hx⟩
  have hc := common_bound p hl hd hg ha fun k hk ↦ by
    rw [← Nat.cast_mul,(he k hk).1]; exact (h k hk).2.2.2.1
  have hf := common_bound p hl hd hg hb fun k hk ↦ by
    rw [← Nat.cast_mul,(he k hk).2]; exact (h k hk).2.2.2.2.1
  have hm : ∑ k ∈ S, tau 2 (s k) * tau 2 (t k) ≤
      tau 2 a * tau 2 b * ∑ k ∈ S, tau 4 (g k) := by
    rw [mul_sum]
    refine sum_le_sum fun k hk ↦ ?_
    have ht (x : ℕ) : tau 2 (x * g k) ≤ tau 2 x * tau 2 (g k) := by
      unfold tau
      rw [← mul_pow]
      exact pow_le_pow_left₀ (divisorCount_nn _) (divisorCount_submul ..) _
    have hs' := ht a
    have ht' := ht b
    rw [(he k hk).1] at hs'
    rw [(he k hk).2] at ht'
    exact (mul_le_mul hs' ht' (tau_nn ..) (mul_nonneg (tau_nn ..) (tau_nn ..))).trans_eq
      (by unfold tau; ring)
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ mul_nonneg (tau_nn ..) (tau_nn ..)) hm 2).trans ?_
  rw [mul_pow,sq (∑ k ∈ S, tau 4 (g k))]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hc hf (sum_nonneg fun _ _ ↦ tau_nn ..)
    (by have := p.pos; positivity)) (sq_nonneg _)).trans_eq ?_
  change _ = _ * (harmonicTerm 4 a * harmonicTerm 4 b)
  unfold tau harmonicTerm
  ring

end
end
end ConductorCutoffs.Restricted
