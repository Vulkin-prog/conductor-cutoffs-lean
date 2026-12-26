module

public import ConductorCutoffs.BlockChoices

/-! # The length hypotheses and a uniform choice of the sieve moment

The same k works for all X ≥ 1. We split at √N X^(1/k), using
the divisor-weighted sieve above it. This avoids an asymptotic
restriction on X in the comparison theorem.
-/

namespace ConductorCutoffs
open Real FreeNumerator

@[expose] public section
noncomputable section

structure Parameters (X M N Q F D : ℝ) : Prop where
  x : M*N = X
  m : 1 ≤ M
  n : 1 ≤ N
  q : 1 ≤ Q
  qx : Q ≤ X
  f : 1 ≤ F
  d : 1 ≤ D

def target (X N F D : ℝ) := 1 / min F D + max F D / N + (max F D)^2 / X

variable {X M N Q F D R η : ℝ} {k a : ℕ}

namespace Parameters
variable (h : Parameters X M N Q F D)
include h

theorem xone : 1 ≤ X := h.q.trans h.qx
theorem xp : 0 < X := zero_lt_one.trans_le h.xone
theorem mp : 0 < M := zero_lt_one.trans_le h.m
theorem np : 0 < N := zero_lt_one.trans_le h.n
theorem qp : 0 < Q := zero_lt_one.trans_le h.q
theorem mx : M ≤ X := h.x ▸ le_mul_of_one_le_right h.mp.le h.n
theorem nx : N ≤ X := h.x ▸ le_mul_of_one_le_left h.np.le h.m
theorem low : 0 < min F D := zero_lt_one.trans_le (le_min h.f h.d)
theorem high : 0 < max F D := h.low.trans_le (min_le_max ..)
theorem goal_pos : 0 < target X N F D :=
  add_pos (add_pos (one_div_pos.mpr h.low) (div_pos h.high h.np))
    (div_pos (sq_pos_of_pos h.high) h.xp)

theorem balancing :
    2 / √N ≤ 1 / min F D + max F D / N := by
  have hn := h.np
  have hl := h.low
  have hh : min F D ≤ max F D := min_le_max ..
  have he : 2 / √N ≤ 1 / min F D + min F D / N := by
    have hs := sqrt_pos_of_pos hn
    rw [show 2 / √N = 2 * √N / N by field_simp; nlinarith [sq_sqrt hn.le]]
    field_simp
    nlinarith [sq_sqrt hn.le,sq_nonneg (min F D - √N)]
  exact he.trans (add_le_add_right (div_le_div_of_nonneg_right hh hn.le) _)

end Parameters

/-- Choose k independently of the lengths and cutoffs. -/
def Sufficient (η : ℝ) (k : ℕ) := 2 ≤ k ∧ 2*(3/2+η) ≤ (k:ℝ)*η

theorem choose_moment (he : 0 < η) : ∃ k, Sufficient η k := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (2:ℝ) (2*(3/2+η)/η))
  have hk' : (2:ℝ) ≤ k := le_trans (le_max_left ..) hk.le
  exact ⟨k,by exact_mod_cast hk', (div_le_iff₀ he).mp ((le_max_right ..).trans hk.le)⟩

theorem choose_exponent (hk : 0 < k) :
    ∃ a : ℕ, 2 ≤ a ∧ 1 ≤ (2:ℝ)^a * (k:ℝ)⁻¹ := by
  refine ⟨k+1,by omega,?_⟩
  rw [← div_eq_mul_inv,one_le_div (by positivity)]
  exact_mod_cast (show k ≤ 2^(k+1) from (Nat.le_succ k).trans (Nat.lt_two_pow_self ..).le)

def slack (X : ℝ) (k : ℕ) := X ^ (k:ℝ)⁻¹

theorem slack_ge (hx : 1 ≤ X) (k : ℕ) : 1 ≤ slack X k :=
  one_le_rpow hx (by positivity)

theorem slack_bound (hx : 1 ≤ X) (hk : 0 < k) {q : ℕ} (hq : (q:ℝ) ≤ 2*X) :
    (q:ℝ)^(k:ℝ)⁻¹ ≤ 2*slack X k := by
  have hp := zero_lt_one.trans_le hx
  refine (rpow_le_rpow (by positivity) hq (by positivity : 0 ≤ (k:ℝ)⁻¹)).trans ?_
  rw [mul_rpow (by norm_num) hp.le,slack]
  exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ) ≤ 2) (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hk))).trans_eq
      (rpow_one _)) (by positivity)

theorem available (h : Parameters X M N Q F D) (hk : Sufficient η k)
    (hl : N ^ (1/2+η : ℝ) ≤ M) :
    √N * (slack X k)^2 ≤ M := by
  have hn := h.np
  have hm := h.mp
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by have := hk.1; omega)
  have he : (2:ℝ) * (k:ℝ)⁻¹ ≤ 1 :=
    by rw [← div_eq_mul_inv,div_le_iff₀ hk0,one_mul]; exact_mod_cast hk.1
  let r := 2 * (k:ℝ)⁻¹
  have hr : r ≤ 1 := he
  have hu : 1/2 + r ≤ (1/2+η) * (1-r) := by
    have hv : (3/2+η)*r ≤ η := by
      unfold r
      rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ hk0]
      nlinarith [hk.2]
    nlinarith
  have hv := (rpow_le_rpow_of_exponent_le h.n hu).trans
    (by rw [rpow_mul hn.le]; exact rpow_le_rpow (by positivity) hl (sub_nonneg.mpr hr) :
      N^((1/2+η)*(1-r)) ≤ M^(1-r))
  have ht : slack X k ^ 2 = M^r * N^r := by
    rw [← mul_rpow hm.le hn.le, h.x,slack, ← rpow_natCast, ← rpow_mul h.xp.le]
    unfold r
    push_cast
    rw [mul_comm]
  rw [ht, sqrt_eq_rpow, mul_left_comm,← rpow_add hn]
  exact (mul_le_mul_of_nonneg_left hv (rpow_nonneg hm.le r)).trans_eq (by
    rw [← rpow_add hm,add_sub_cancel, rpow_one])

theorem large_conductor (hn : 1 ≤ N) (hx : N ≤ X) (hk : 0 < k)
    (h : √N * slack X k < R) : N ≤ R ^ (2 - (k:ℝ)⁻¹ : ℝ) := by
  have hv := slack_ge (hn.trans hx) k
  have hs : 1 ≤ √N := by simpa using sqrt_le_sqrt hn
  have hr : 1 ≤ R := (one_le_mul_of_one_le_of_one_le hs hv).trans h.le
  have hp := zero_lt_one.trans_le hr
  rcases le_total R X with he|he
  · rw [rpow_sub hp,rpow_two, le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow hp.le he (by positivity : 0 ≤ (k:ℝ)⁻¹)) (zero_le_one.trans hn)) ?_
    have ht := pow_le_pow_left₀ (by have := zero_le_one.trans hv; positivity) h.le 2
    rw [mul_pow,sq_sqrt (zero_le_one.trans hn)] at ht
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ hv (by decide : 2 ≠ 0))
      (zero_le_one.trans hn)).trans ht
  · refine (hx.trans he).trans ?_
    exact (rpow_one R).symm.le.trans (rpow_le_rpow_of_exponent_le hr
      (by linarith [inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hk : (1:ℝ) ≤ k)]))

end
end
end ConductorCutoffs
