module

public import ConductorCutoffs.ResonatorPeak
public import ConductorCutoffs.TiltedPrices

/-! # Absorption of exceptional pairs and the finite partition cost -/

namespace ConductorCutoffs.Resonator
open Real Finset Filter Primes
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {s a b : Finset ℕ} {m n p : ℕ} {R : ℕ → ℝ} {y z : ℝ}
variable {η B C σ θ t A D ε : ℝ}
variable {ι : Type*} {P : Classes ι}
variable {F K L h c δ : ℝ} {T : Finset (ℕ → ℝ)}

theorem absorb_loss (hh : h < F) :
    ∀ᶠ y : ℝ in atTop, 6 * loss y * exp (h*S y) ≤ exp (F*S y) := by
  let k := (1/step+1)*2
  have hk : 0 < k := by unfold k; have := step_pos; positivity
  filter_upwards [Tilted.power_small (show 0 < 3*k by positivity) 2 (sub_pos.mpr hh)] with y hy
  refine (mul_le_mul_of_nonneg_right (show 6 * loss y ≤ (3*k*y)^2 by
    have hu := sq_nonneg (k*y)
    rw [show loss y = (k*y)^2 by unfold k loss; ring]
    linarith) (exp_pos (h*S y)).le).trans ?_
  exact (mul_le_mul_of_nonneg_right hy (exp_pos _).le).trans_eq (by rw [← exp_add]; ring_nf)

theorem remote_cost (hK : 0 < K) (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, 2*y^(1/4:ℝ)*(K*S y) ≤ c*y := by
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (tendsto_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).eventually
      (eventually_ge_atTop (2*K/c))] with y hy hl hh
  have hp := zero_lt_one.trans hy
  have ht := rpow_pos_of_pos hp (1/4)
  have he : S y ≤ √y := sqrt_le_sqrt (div_le_self hp.le hl)
  have hu : 2*K ≤ c*y^(1/4:ℝ) := by rw [mul_comm c]; exact (div_le_iff₀ hc).mp hh
  calc
    _ ≤ y^(1/4:ℝ)*√y*(2*K) := by
      convert mul_le_mul_of_nonneg_left he (show 0 ≤ 2*y^(1/4:ℝ)*K by positivity) using 1 <;> ring
    _ ≤ y^(1/4:ℝ)*√y*(c*y^(1/4:ℝ)) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by
      rw [show y^(1/4:ℝ)*√y*(c*y^(1/4:ℝ)) =
        c*(y^(1/4:ℝ)*y^(1/4:ℝ)*√y) by ring,← rpow_add hp,
        show (1/4:ℝ)+1/4=1/2 by norm_num,← sqrt_eq_rpow,mul_self_sqrt hp.le]

theorem far_small (hc : 0 < c) (h : ℝ) :
    ∀ᶠ y : ℝ in atTop, exp (-c*y) ≤ exp (h*S y) := by
  filter_upwards [eventually_gt_atTop 1,H_top.eventually (eventually_ge_atTop (-h/c))]
    with y hy hh
  have hu := (div_le_iff₀ hc).mp hh
  rw [exp_le_exp]
  conv_lhs => rw [← SH hy]
  linarith [mul_le_mul_of_nonneg_right hu (S_pos hy).le]

theorem tall_small (he : 0 < η) (h K : ℝ) :
    ∀ᶠ y : ℝ in atTop, exp (-(log 2)*η*S y^2) * exp (2*K*S y) ≤ exp (h*S y) := by
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_gt_atTop 1,S_top.eventually (eventually_ge_atTop
    ((2*K-h)/(log 2*η)))] with y hy hh
  have hu := (div_le_iff₀ (mul_pos hl he)).mp hh
  rw [← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hu (S_pos hy).le]

theorem discard_small (hd : 0 < δ) (K : ℝ) (N : ℕ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ᶠ y : ℝ in atTop,
      ∀ size total : ℝ, size ≤ 2*S y^2 → total ≤ K*S y →
        2 * (N * exp (2*t^2*size+2*total-t*(δ*S y^2))) ≤ 1/2 := by
  let t := min 1 (δ/8)
  have ht : 0 < t := by unfold t; positivity
  have hh : 4*t^2 ≤ t*δ/2 := by
    have := mul_le_mul_of_nonneg_left (show t ≤ δ/8 from min_le_right _ _) ht.le
    linarith
  refine ⟨t,ht,min_le_left _ _,?_⟩
  filter_upwards [eventually_gt_atTop 1,
    S_top.eventually (eventually_ge_atTop ((2*K+1)/(t*δ/2))),
    absorb (4*N) (by norm_num : (-1:ℝ) < 0)] with y hy hl hu a b ha hb
  have hs := S_pos hy
  have he := (div_le_iff₀ (by positivity : 0 < t*δ/2)).mp hl
  have he' : 2*t^2*a+2*b-t*(δ*S y^2) ≤ (-1)*S y := by
    linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg t),hb,
      mul_le_mul_of_nonneg_right he hs.le,mul_le_mul_of_nonneg_right hh (sq_nonneg (S y))]
  have h' := mul_le_mul_of_nonneg_left (exp_le_exp.mpr he') (Nat.cast_nonneg (α := ℝ) N)
  rw [zero_mul,exp_zero] at hu
  linarith

theorem small_all (C : ℝ) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, (2*C^2+1)/log y ≤ ε := by
  have hl := (tendsto_const_nhds (x := (2*C^2+1))).div_atTop tendsto_log_atTop
  exact hl.eventually (ge_mem_nhds he)

theorem loss_tolerance (hh : h < L) :
    ∃ ε : ℝ, 0 < ε ∧ h < L/(1+ε) := by
  let ε := (L-h)/(2*(|h|+1))
  have he : 0 < ε := div_pos (sub_pos.mpr hh) (by positivity)
  have ht : ε*(2*(|h|+1)) = L-h := div_mul_cancel₀ _ (by positivity)
  exact ⟨ε,he,(lt_div_iff₀ (by positivity)).mpr (by
    linarith [mul_le_mul_of_nonneg_right (le_abs_self h) he.le])⟩

end
end
end ConductorCutoffs.Resonator
