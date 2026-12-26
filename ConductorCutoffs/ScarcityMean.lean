module

public import ConductorCutoffs.ScarcityCost

/-! # Large-prime exponential moments at every strictly subcritical tilt -/

namespace ConductorCutoffs.Scarcity
open Real Finset Filter
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Euler Primes Sieve FreeNumerator
variable {ι : Type*} [Fintype ι] {y v X Q h ε δ : ℝ} {n p : ℕ}

theorem sublinear (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, 2 * y^(1-δ) ≤ y ∧
      4*y^(1-δ) * (6*log y) ≤ ε*y := by
  have hh : Tendsto (fun y : ℝ ↦ log y / y^δ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hd).tendsto_div_nhds_zero
  filter_upwards [hh.eventually (gt_mem_nhds (show 0 < ε/24 by positivity)),
    eventually_gt_atTop 1,(tendsto_rpow_atTop hd).eventually (eventually_ge_atTop 2)]
    with y hy h hp
  have hn := zero_lt_one.trans h
  have ht := rpow_pos_of_pos hn δ
  have hb := (div_lt_iff₀ ht).mp hy
  rw [rpow_sub hn,Real.rpow_one]
  constructor
  · rw [← mul_div_assoc,div_le_iff₀ ht]
    exact (mul_le_mul_of_nonneg_right hp hn.le).trans_eq (mul_comm ..)
  · have hh' : 24 * log y ≤ ε * y^δ := by linarith
    calc
      _ = (y/y^δ)*(24*log y) := by ring
      _ ≤ y/y^δ*(ε*y^δ) := mul_le_mul_of_nonneg_left hh' (by positivity)
      _ = _ := by field_simp

theorem exponential (hd : 0 < δ) (hd' : δ < 1) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ {Q : ℝ}, 0 < Q → Q ≤ (exp y)^3 →
      ∑ n ∈ box Q, exp ((1-δ)*log y * count y n) ≤ Q * exp (ε*y) := by
  have he' : 0 < ε/2 := by positivity
  have ht := tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop he')
  filter_upwards [sublinear hd he',eventually_gt_atTop 1,
    harmonic_power (A := 4) (by norm_num),ht.eventually (eventually_ge_atTop 2)]
    with y h hy hh h₂ Q hq hu
  have hp := zero_lt_one.trans hy
  have hv := one_le_rpow hy.le (sub_nonneg.mpr hd'.le)
  have hc : 2*Q ≤ exp (4*y) := by
    have hu' : Q ≤ (exp y)^(3:ℝ) := by norm_cast
    simpa only [show (3:ℝ)+1=4 by norm_num] using power_range hy hu'
  rw [← log_rpow hp]
  refine (box_cost h.1 hv hq).trans ?_
  have hb := (mul_le_mul_of_nonneg_left (hh _ hc) (show 0 ≤ 4*y^(1-δ) by positivity)).trans h.2
  change 2 ≤ exp (ε/2*y) at h₂
  rw [mul_comm (2:ℝ) Q] at hb
  rw [show ε*y = ε/2*y+ε/2*y by ring,exp_add,mul_comm (2:ℝ) Q,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul h₂ (exp_le_exp.mpr hb) (exp_pos _).le (exp_pos _).le) hq.le

theorem count_mass (P : Classes ι) (ha : P.admissible n) (hy : 1 < y) :
    log y * count y n = y * Profiles.mass (emp P y n) := by
  rw [mass_emp P ha,S_sq hy,count]
  have hl := log_pos hy
  have hh := zero_lt_one.trans hy
  field_simp

theorem empirical (P : Classes ι) (hd : 0 < δ) (hd' : δ < 1) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ {Q : ℝ}, 0 < Q → Q ≤ (exp y)^3 →
      ∑ n ∈ box Q with P.admissible n, exp ((1-δ)*y * Profiles.mass (emp P y n)) ≤
        Q * exp (ε*y) := by
  filter_upwards [exponential hd hd' he,eventually_gt_atTop 1] with y H hy Q hq hu
  refine le_trans ?_ (H hq hu)
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg
    (filter_subset P.admissible (box Q)) (fun _ _ _ ↦ (exp_pos _).le))
  refine sum_congr rfl fun n hn ↦ ?_
  rw [mul_assoc,mul_assoc (1-δ) (log y),count_mass P (mem_filter.mp hn).2 hy]

/-- Equation (scarcity) with ε in place of the little-oh term. -/
theorem scarcity (hh : 0 < h) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ {Q : ℝ}, 0 < Q → Q ≤ (exp y)^3 →
      (((box Q).filter (fun n ↦ h*S y^2 ≤ count y n)).card : ℝ) / Q ≤ exp ((-h+ε)*y) := by
  let δ := min (ε/2/h) (1/2)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hu : δ*h ≤ ε/2 := (le_div_iff₀ hh).mp (min_le_left _ _)
  filter_upwards [exponential hd hd' (show 0 < ε/2 by positivity),eventually_gt_atTop 1]
    with y H hy Q hq hQ
  let T := (box Q).filter (fun n ↦ h*S y^2 ≤ count y n)
  have hl := log_pos hy
  have hp := zero_lt_one.trans hy
  have hb : (T.card:ℝ) * exp ((1-δ)*h*y) ≤ Q * exp (ε/2*y) := by
    refine le_trans ?_ (H hq hQ)
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans (sum_le_sum (g := fun n ↦ exp ((1-δ)*log y * count y n)) ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ (exp_pos _).le))
    intro n hn
    rw [exp_le_exp]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mem_filter.mp hn).2
      (mul_nonneg (sub_nonneg.mpr hd'.le) hl.le))
    rw [S_sq hy]
    field_simp
  rw [div_le_iff₀ hq,← mul_le_mul_iff_left₀ (exp_pos ((1-δ)*h*y))]
  refine hb.trans ?_
  rw [mul_comm _ Q,mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    linarith [mul_le_mul_of_nonneg_right hu hp.le])) hq.le

end
end
end ConductorCutoffs.Scarcity
