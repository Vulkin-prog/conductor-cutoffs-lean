module

public import ConductorCutoffs.BlockMean

/-! # The unweighted second moment in the two length regimes -/

namespace ConductorCutoffs.Proj
open Finset FreeNumerator FreeNumerator.Conduct Real

@[expose] public section
noncomputable section

variable {a k : ℕ} {X Q M N R Y Z F D : ℝ} {κ : Type*}
    {T : Finset κ} {I J : ℕ → κ → Finset ℕ} {z : Data}

def fullLoss (a k : ℕ) := 3 + max (ordinary (a+1)) (weightedLoss 2 k)

theorem mean_second (p : Logs X Z) (b : Parameters X M N Q F D)
    (h : Layer M N Q T I J) (hz : Data.Ok z M N Q)
    (hr : R ∈ bands Q) (hy : Y ∈ bands Q)
    (hk : 0 < k) (ha : 2 ≤ a) (he : 1 ≤ 2^a*(k:ℝ)⁻¹)
    (hm : √N * (slack X k)^2 ≤ M) :
    squareSum Q (fun _ ↦ 1) (family z F D R Y T I J) ≤
      bound X Q Z (5 * target X N F D) (fullLoss a k) := by
  have hr' := cover_pos hr
  have hy' := cover_pos hy
  have hpos := b.goal_pos
  by_cases hv : valid F D R Y
  case neg =>
    rw [no_cost Q hr' hy' hv]
    exact bound_nn p b.qp.le (by positivity) _
  rcases le_or_gt R (√N * slack X k) with hs|hs
  · have hl := slack_ge b.xone k
    refine le_trans ?_ (bound_mono p b.qp.le (by positivity : 0 ≤ 5 * target X N F D)
      le_rfl (Nat.add_le_add_left (le_max_left ..) 3))
    refine mean_cost p b hr' hy' (mul_nonneg (by norm_num) (zero_le_one.trans hl))
      ?_ (band_one p (h.input hz b hr) (a+1)) (rate_small b hr' hy' hv hm hs)
    intro q hq
    have hu := (le_box b.qp.le hq).trans (by linarith [b.qx] : 2*Q ≤ 2*X)
    rw [one_mul]
    exact weighted_choice p (h.chunks hz b.m hq) (pos_box hq) hu hr' hy' (by positivity)
      ha he (slack_bound b.xone hk hu) (z.c q) F D z.β (I q)
  · refine le_trans ?_ (bound_mono p b.qp.le (by positivity : 0 ≤ 3 * target X N F D)
      (by linarith) (Nat.add_le_add_left (le_max_right ..) 3))
    refine mean_cost p b hr' hy' zero_le_one ?_
      (band_tau p (h.input hz b hr) 2 hk (large_conductor b.n b.nx hk hs))
      (rate_wide b hr' hy' hv (wide_of_slack b.xone hm))
    intro q hq
    have hu := (le_box b.qp.le hq).trans (by linarith [b.qx] : 2*Q ≤ 2*X)
    rw [one_mul]
    exact (unweighted_choice p (h.chunks hz b.m hq) (pos_box hq) hu hr' hy'
      (z.c q) F D z.β (I q)).trans
        (mul_le_mul_of_nonneg_left (B_absorb ..)
          (cost_nn p.pos.le b.mp.le hr'.le hy'.le zero_le_one))

end
end
end ConductorCutoffs.Proj
