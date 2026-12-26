module

public import ConductorCutoffs.PrimeAbel

/-! # Reciprocal mass on logarithmic windows, uniformly in both endpoints -/

namespace ConductorCutoffs.Primes
open MeasureTheory Real Filter Finset
open scoped ENNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {P : Set ℕ} {a b ε A B y : ℝ}

theorem scaled_count (P : Set ℕ) {x : ℝ} (hx : 1 < x) :
    ratio P x * base x = count P x / x^2 := by
  have := log_pos hx
  have := zero_lt_one.trans hx
  rw [ratio,base]
  field_simp

theorem Density.uniform (hd : Density P b) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ A B : ℝ, y ≤ A → A ≤ B →
      |sumInv P A B - b*(log (log B) - log (log A))| ≤
        2*ε + ε * (log (log B) - log (log A)) := by
  have hu := (Metric.tendsto_nhds.mp hd ε he).and (Metric.tendsto_nhds.mp hd.endpoint ε he)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hu
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (1:ℝ)] with y hy hy' A B ha hab
  have hp := hy'.trans_le ha
  have hi := base_integral hp hab
  have hj := basic (P := P) (zero_lt_one.trans hp) hab
  have hl (x : ℝ) (hx : A ≤ x) : |count P x / x| < ε := by
    simpa only [Real.dist_eq,sub_zero] using (hN x (hy.trans (ha.trans hx))).2
  have hm (x : ℝ) (hx : x ∈ Set.Icc A B) :
      (b-ε)*base x ≤ count P x/x^2 ∧ count P x/x^2 ≤ (b+ε)*base x := by
    have H := (hN x (hy.trans (ha.trans hx.1))).1
    rw [Real.dist_eq,abs_lt] at H
    have h1 := hp.trans_le hx.1
    have hn : 0 ≤ base x :=
      (one_div_pos.mpr (mul_pos (zero_lt_one.trans h1) (log_pos h1))).le
    rw [← scaled_count P h1]
    exact ⟨mul_le_mul_of_nonneg_right (by linarith) hn,mul_le_mul_of_nonneg_right (by linarith) hn⟩
  have h1 := setIntegral_mono_on (hi.1.const_mul (b-ε)) hj.1 measurableSet_Icc
    (fun x hx ↦ (hm x hx).1)
  have h2 := setIntegral_mono_on hj.1 (hi.1.const_mul (b+ε)) measurableSet_Icc
    (fun x hx ↦ (hm x hx).2)
  rw [integral_const_mul,hi.2] at h1 h2
  have h3 := abs_lt.mp (hl A le_rfl)
  have h4 := abs_lt.mp (hl B hab)
  rw [hj.2,abs_le]
  constructor <;> linarith

theorem window_id (hy : 1 < y) (ha : 0 < A) (hb : 0 < B) :
    log (log (y^B)) - log (log (y^A)) = log B - log A := by
  have hp := zero_lt_one.trans hy
  rw [log_rpow hp,log_rpow hp,log_mul hb.ne' (log_pos hy).ne',log_mul ha.ne' (log_pos hy).ne']
  ring

theorem Density.windows (hd : Density P b) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ A B : ℝ, 1 ≤ A → A ≤ B →
      |sumInv P (y^A) (y^B) - b*(log B-log A)| ≤ ε*(2+log B-log A) := by
  filter_upwards [hd.uniform he,eventually_gt_atTop (1:ℝ)] with y hy hh A B ha hab
  have h1 := zero_lt_one.trans_le ha
  have hu := hy (y^A) (y^B) (Real.self_le_rpow_of_one_le hh.le ha)
    (rpow_le_rpow_of_exponent_le hh.le hab)
  rw [window_id hh h1 (h1.trans_le hab)] at hu
  exact hu.trans_eq (by ring)

theorem Density.window_lim (hd : Density P b) (ha : 1 ≤ A) (hab : A ≤ B) :
    Tendsto (fun y : ℝ ↦ sumInv P (y^A) (y^B)) atTop (𝓝 (b*(log B-log A))) := by
  refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
  have hpos : 0 < 2+log B-log A := by linarith [log_le_log (zero_lt_one.trans_le ha) hab]
  filter_upwards [hd.windows (show 0 < ε/2/(2+log B-log A) by positivity)] with y hy
  rw [Real.dist_eq]
  exact (hy A B ha hab).trans_lt (by rw [div_mul_cancel₀ _ hpos.ne']; linarith)

end
end
end ConductorCutoffs.Primes
