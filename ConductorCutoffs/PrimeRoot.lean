module

public import ConductorCutoffs.PrimeUniform

/-! # An elementary square-root weighted prime bound -/

namespace ConductorCutoffs.Primes
open MeasureTheory Real Filter Finset
open scoped ENNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

def thetaRoot (x : ℝ) :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, log (p:ℝ) / √(p:ℝ)

def rootMass (x : ℝ) :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / √(p:ℝ)

variable {x : ℝ}

theorem theta_step (hx : 1 ≤ x) : thetaRoot x ≤ thetaRoot (x/4) + 6*√x := by
  have hp := zero_lt_one.trans_le hx
  let T := Nat.primesLE ⌊x⌋₊
  let U := Nat.primesLE ⌊x/4⌋₊
  have hs : U ⊆ T := Nat.primesLE_mono (Nat.floor_mono (by linarith))
  have hl (p : ℕ) (h : p ∈ T) : 0 ≤ log (p:ℝ) :=
    log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE h).pos)
  have he : thetaRoot x - thetaRoot (x/4) =
      ∑ p ∈ T \ U, log (p:ℝ)/√(p:ℝ) := (sum_sdiff_eq_sub hs).symm
  rw [← sub_le_iff_le_add',he]
  have hh : ∑ p ∈ T \ U, log (p:ℝ)/√(p:ℝ) ≤
      ∑ p ∈ T \ U, 2/√x * log (p:ℝ) := by
    refine sum_le_sum fun p h ↦ ?_
    obtain ⟨ht,hu⟩ := mem_sdiff.mp h
    have hu' : x/4 < p := by
      by_contra! hle
      exact hu (Nat.mem_primesLE.mpr ⟨Nat.le_floor hle,Nat.prime_of_mem_primesLE ht⟩)
    have h1 := sqrt_le_sqrt hu'.le
    rw [sqrt_div hp.le,show √(4:ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num] at h1
    have h2 : (0:ℝ) < p := by linarith
    rw [div_eq_mul_inv,mul_comm (2/√x)]
    exact mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀ (by positivity)).mpr
      (by field_simp; linarith)) (hl p ht)
  refine hh.trans ((sum_le_sum_of_subset_of_nonneg sdiff_subset
    (fun p h _ ↦ mul_nonneg (by positivity) (hl p h))).trans ?_)
  rw [← Finset.mul_sum]
  have ht : ∑ p ∈ T, log (p:ℝ) ≤ 3*x := by
    rw [show (∑ p ∈ T, log (p:ℝ)) = Chebyshev.theta x from
      (Chebyshev.theta_eq_sum_primesLE x).symm]
    exact (Chebyshev.theta_le_log4_mul_x hp.le).trans (mul_le_mul_of_nonneg_right
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]) hp.le)
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_
  field_simp
  nlinarith [sq_sqrt hp.le]

theorem theta_root (x : ℝ) : thetaRoot x ≤ 12*√x := by
  suffices hh : ∀ n : ℕ, ∀ t : ℝ, t < 4^n → thetaRoot t ≤ 12*√t by
    obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).eventually
      (eventually_gt_atTop x)).exists
    exact hh n x hn
  have hsmall (t : ℝ) (ht : t < 1) : thetaRoot t ≤ 12*√t := by
    rw [thetaRoot,Nat.floor_eq_zero.mpr ht,Nat.primesLE_zero,sum_empty]
    positivity
  intro n
  induction n with
  | zero => intro t ht; exact hsmall t (by simpa using ht)
  | succ n ih =>
    intro t ht
    rcases lt_or_ge t 1 with h|h
    · exact hsmall t h
    · have h1 := theta_step h
      rw [pow_succ] at ht
      have h2 := ih (t/4) (by linarith)
      rw [sqrt_div (by linarith : 0 ≤ t),show √(4:ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num] at h2
      linarith

theorem rootMass_bound :
    ∀ᶠ x in atTop, rootMass x ≤ 28*√x/log x := by
  have hc := (all_density.comp tendsto_sqrt_atTop).eventually
    (gt_mem_nhds (by norm_num : (1:ℝ) < 2))
  filter_upwards [hc,eventually_gt_atTop (1:ℝ)] with x hh hx
  have hp := zero_lt_one.trans hx
  have hl := log_pos hx
  let T := Nat.primesLE ⌊x⌋₊
  let S := initial {p : ℕ | p.Prime} √x
  have h1 : (S.card:ℝ) ≤ 4*√x/log x := by
    change (S.card:ℝ)*log (√x)/√x < 2 at hh
    rw [log_sqrt hp.le,div_lt_iff₀ (by positivity)] at hh
    rw [le_div_iff₀ hl]
    linarith
  have h2 : rootMass x ≤ (∑ p ∈ T, if p ∈ S then (1:ℝ) else 0) +
      (2/log x)*thetaRoot x := by
    simp only [rootMass,thetaRoot,Finset.mul_sum,T]
    rw [← sum_add_distrib]
    refine sum_le_sum fun p h ↦ ?_
    have hpr := Nat.prime_of_mem_primesLE h
    have hu : (1:ℝ) ≤ p := by exact_mod_cast hpr.pos
    have hn := zero_lt_one.trans_le hu
    by_cases hps : p ∈ S
    · rw [ite_eq_left hps]
      have h3 := log_nonneg hu
      exact (one_div_le_one_div_of_le one_pos (by simpa using sqrt_le_sqrt hu)).trans
        (by rw [div_one]; exact le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right hps,zero_add]
      have hv : √x < p := lt_of_not_ge (fun hle ↦
        hps ((mem_initial (sqrt_nonneg x)).mpr ⟨hle,hpr⟩))
      have ht := log_lt_log (sqrt_pos_of_pos hp) hv
      rw [log_sqrt hp.le] at ht
      field_simp
      linarith
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h2
  have h3 : ((T.filter (· ∈ S)).card:ℝ) ≤ (S.card:ℝ) :=
    Nat.cast_le.mpr (card_le_card fun _ h ↦ (mem_filter.mp h).2)
  have he := mul_le_mul_of_nonneg_left (theta_root x) (show (0:ℝ) ≤ 2/log x by positivity)
  refine h2.trans ((add_le_add (h3.trans h1) he).trans_eq ?_)
  ring

end
end
end ConductorCutoffs.Primes
