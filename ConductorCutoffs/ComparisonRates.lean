module

public import ConductorCutoffs.LengthRegime

/-! # The rates after averaging a block -/

namespace ConductorCutoffs.Proj
open Real FreeNumerator

@[expose] public section
noncomputable section

def rate (M N R Y G : ℝ) := (1/Y+G/M)*(1+R^2/N)

variable {X M N Q F D R Y Z G : ℝ} {k : ℕ}

theorem cost_rate (h : Parameters X M N Q F D) (hr : 0 < R) (hy : 0 < Y)
    (G Z : ℝ) (j : ℕ) :
    cost Z M R Y G * (Z^j * Q * factor N R) =
      Z^(3+j) * Q * X^2 * rate M N R Y G := by
  have hn := h.np
  have hm := h.mp
  rw [cost,factor,rate,pow_add,← h.x]
  field_simp

theorem rate_expand (h : Parameters X M N Q F D) (hr : 0 < R) (hy : 0 < Y)
    (G : ℝ) (hv : valid F D R Y) :
    rate M N R Y G ≤ 2*(1/min F D + max F D/N) + G/M + G*R^2/X := by
  have hn := h.np
  have hm := h.mp
  have hl := h.low
  obtain ⟨hl',hu,hry⟩ := hv
  have h1 : 1/Y ≤ 2*(1/min F D) := by field_simp; linarith
  have h2 : R^2 / (Y*N) ≤ 2*(max F D/N) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hry hr.le,mul_le_mul_of_nonneg_left hu hy.le]
  have he : rate M N R Y G = 1/Y + R^2 / (Y*N) + G/M + G*R^2/X := by
    rw [rate,← h.x]
    field_simp
    ring
  rw [he]
  linarith

theorem rate_one (h : Parameters X M N Q F D) (hr : 0 < R) (hy : 0 < Y)
    (hv : valid F D R Y) :
    rate M N R Y 1 ≤ 2 * target X N F D + 1/M := by
  have ht := rate_expand h hr hy 1 hv
  rw [one_mul] at ht
  have hu := div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hr.le hv.2.1 2) h.xp.le
  unfold target
  linarith [div_nonneg (sq_nonneg (max F D)) h.xp.le]

theorem rate_wide (h : Parameters X M N Q F D) (hr : 0 < R) (hy : 0 < Y)
    (hv : valid F D R Y) (hm : √N ≤ M) :
    rate M N R Y 1 ≤ 3 * target X N F D := by
  have hs := sqrt_pos_of_pos h.np
  have hu : 1/M ≤ 2/√N := (one_div_le_one_div_of_le hs hm).trans
    (div_le_div_of_nonneg_right (by norm_num) hs.le)
  have he := hu.trans h.balancing
  have hh : 1/M ≤ target X N F D := he.trans
    (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) h.xp.le))
  linarith [rate_one h hr hy hv]

theorem rate_small (h : Parameters X M N Q F D) (hr : 0 < R) (hy : 0 < Y)
    (hv : valid F D R Y)
    (hm : √N * (slack X k)^2 ≤ M) (hR : R ≤ √N * slack X k) :
    rate M N R Y (2*slack X k) ≤ 5 * target X N F D := by
  have hx := h.xp
  have hn := h.np
  have hm' := h.mp
  have hs := sqrt_pos_of_pos hn
  have he := slack_ge h.xone k
  have hl := zero_lt_one.trans_le he
  have h1 : 2*slack X k / M ≤ 2 / √N := by
    have hu := (mul_le_mul_of_nonneg_left (le_self_pow₀ he (by decide : 2 ≠ 0)) hs.le).trans hm
    field_simp
    linarith
  have h2 : 2*slack X k * R^2 / X ≤ 2*(max F D/N) := by
    have hu : R * slack X k ≤ M :=
      (mul_le_mul_of_nonneg_right hR hl.le).trans (by rw [mul_assoc,← sq]; exact hm)
    have hh := (mul_le_mul_of_nonneg_left hu hr.le).trans
      (mul_le_mul_of_nonneg_right hv.2.1 hm'.le)
    rw [← h.x] at hh ⊢
    field_simp
    nlinarith
  refine (rate_expand h hr hy _ hv).trans ?_
  unfold target
  linarith [h.balancing,div_nonneg (sq_nonneg (max F D)) hx.le,one_div_pos.mpr h.low]

theorem wide_of_slack (hx : 1 ≤ X) (hm : √N * (slack X k)^2 ≤ M) : √N ≤ M :=
  (le_mul_of_one_le_right (sqrt_nonneg _) (one_le_pow₀ (slack_ge hx _))).trans hm

end
end
end ConductorCutoffs.Proj
