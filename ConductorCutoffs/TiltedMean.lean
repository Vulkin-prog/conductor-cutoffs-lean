module

public import ConductorCutoffs.TiltedBand
public import ConductorCutoffs.ComparisonUpper

/-! # Exponential tilting on all monotone regions and all lengths -/

namespace ConductorCutoffs.Tilted
open Real Finset Filter FreeNumerator FreeNumerator.Conduct Sieve Proj
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {X N M F D V R Y L Q C U T₁ T₂ : ℝ} {w v : ℕ → ℝ} {q f : ℕ} {κ : Type*}
    {α β : ℕ → ℂ} {T : Finset κ} {I J : ℕ → κ → Finset ℕ} {z : Data} {u : Region}
    {A : ℕ → Prop} [DecidablePred A]
    (h : Prices A w v X N V T₁ T₂)
include h

theorem Prices.band (p : Logs X L) (hr : RangeData X Q N R β T I) :
    ∑ q ∈ box Q, B q R (Euler.induced A w v) (fun _ ↦ 1) β T (I q) / T₂ ≤
      L^3 * Q * factor N R := by
  let c := Euler.induced A w v
  have hw : Weight c := Euler.induced_weight h.down h.hw h.hv
  have hu := induction_one (fun _ ↦ True) hw Euler.Z_tilt hr
  rw [restricted,show (box Q).filter (fun _ ↦ True) = box Q by simp] at hu
  have hx := p.x
  have hn := hr.n
  have hq := hr.q
  have hr' := hr.r
  have hl := log_nonneg (show 1 ≤ 2*X by linarith)
  have hc : 896 * (1+log (2*X))^2 ≤ L^3 := by
    rw [show 3 = 1+2 from rfl,pow_add,pow_one]
    exact mul_le_mul (p.extra (by norm_num)) (pow_le_pow_left₀ (by positivity) p.l _)
      (by positivity) p.pos.le
  have hf := factor_nn (show 0 ≤ N by linarith) (show 0 ≤ R by linarith)
  have hh : 896 * (1+log (2*X))^2 * D₁ X c Euler.Z * D₂ N c Euler.Z *
      N^2 * (1/R+R/N) ≤ L^3 * T₂ * factor N R := by
    rw [mul_assoc _ (N^2),mul_assoc _ (D₁ X c Euler.Z)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hc h.second
      (mul_nonneg (D₁_nonneg _ hw Euler.Z_tilt) (D₂_nonneg ..))
      (pow_nonneg p.pos.le _)) hf
  rw [← Finset.sum_div,div_le_iff₀ h.t2]
  refine ((div_le_iff₀ hq).mp (hu.trans hh)).trans_eq ?_
  ring

theorem Prices.mean_block (p : Logs X L) (b : Parameters X M N Q F D)
    (hu : max F D ≤ V) (hl : Layer M N Q T I J) (hz : z.Ok M N Q)
    (hr : R ∈ bands Q) (hy : Y ∈ bands Q) :
    squareSum Q (mask A v (T₁*T₂)) (family z F D R Y T I J) ≤
      bound X Q L (2*target X N F D + 1/M) (3+3) := by
  have hr' := cover_pos hr
  have hy' := cover_pos hy
  by_cases hv : valid F D R Y
  · refine mean_cost p b hr' hy' zero_le_one ?_ (h.band p (hl.input hz b hr))
      (rate_one b hr' hy' hv)
    intro q hq
    exact h.block_bound p (hl.chunks hz b.m hq) (pos_box hq)
      ((le_box b.qp.le hq).trans (by linarith [b.qx])) hr' hy' (hv.2.1.trans hu)
      (z.c q) F D z.β (I q)
  · rw [no_cost Q hr' hy' hv]
    exact bound_nn p b.qp.le (by have := b.goal_pos; have := b.mp; positivity) _

theorem Prices.layers (p : Logs X L) (b : Parameters X M N Q F D)
    (hu : max F D ≤ V) (hz : z.Ok M N Q) :
    LayerBound M N Q F D L (2*target X N F D + 1/M) z (mask A v (T₁*T₂))
      (2+(2+(3+3))) := by
  intro T I J hl
  rw [b.x]
  refine assemble p b hz (fun _ hq ↦ h.support (pos_box hq)) ?_
    (fun _ hr _ hy ↦ h.mean_block p b hu hl hz hr hy)
  have := b.goal_pos
  have := b.mp
  positivity

theorem Prices.mean (b : Parameters X M N Q F D) (hc : max F D ≤ V) (hz : z.Ok M N Q)
    (hu : u.Ok M N Q) :
    ∑ q ∈ box Q with A q, v q * sizeAt Q X (discrepancy z u F D) q ^ 2 ≤
      Q * ((logarithm X)^12 * (2*target X N F D + 1/M)) * (T₁*T₂) := by
  have p := log_allowance b.xone
  have ht := b.goal_pos
  have hm := b.mp
  have hw : ∀ q ∈ box Q, 0 ≤ mask A v (T₁*T₂) q := fun _ hq ↦ h.support (pos_box hq)
  have H := normalize_mean b hw (Layers.mean p b hu hw (by positivity) (h.layers p b hc hz))
  rw [← div_le_iff₀ (mul_pos h.t1 h.t2),Finset.sum_div,sum_filter]
  refine le_trans (le_of_eq ?_) H
  refine sum_congr rfl fun q _ ↦ ?_
  simp only [mask,ite_mul,zero_mul,div_mul_eq_mul_div]

end
end
end ConductorCutoffs.Tilted
