module

public import ConductorCutoffs.EulerConditions

/-! # The divisor cost and the exact cancellation of the empirical test -/

namespace ConductorCutoffs.Euler
open Finset Filter Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Primes Profiles
variable {ι : Type*} [Fintype ι] (P : Classes ι) (W : Trial ι) {p n : ℕ} {y : ℝ}

def exponentJ (y : ℝ) (n p : ℕ) :=
  if (p:ℝ) ≤ y then 4*(1/√(p:ℝ))
  else (n.factorization p:ℝ) * cost P W y p / S y

theorem J_estimate (hy : 1 < y) (hn : 0 < n) :
    J (mainWeight P W y) n ≤ exp (∑ p ∈ n.primeFactors, exponentJ P W y n p) := by
  have hw := main_tilt P W y
  have hs := S_pos hy
  have hl := J_weight hw
  have hu := weight_prod hl (J_one hw).le n.primeFactors (fun p ↦ p ^ n.factorization p)
    (fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
  rw [← Nat.prod_primeFactors_pow_factorization hn.ne'] at hu
  rw [exp_sum]
  refine hu.trans (Finset.prod_le_prod₀ (fun p hp ↦ hl.nn
    (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)) fun p h ↦ ?_)
  have hp := Nat.prime_of_mem_primeFactors h
  have hp' := (Nat.cast_pos (α := ℝ)).mpr hp.pos
  rw [J_local hw hp,exponentJ]
  split
  next h =>
    rw [price_small P W hp h,one_div]
    refine (finite_geom (by positivity) (inv_sqrt_le hp) _).trans ?_
    rw [add_comm]
    exact add_one_le_exp _
  next h =>
    have hv := hw.pos hp.pos
    refine (finite_geom_exp (inv_pos.mpr hv).le
      ((inv_le_one₀ hv).mpr (price_ge P W y p hp)) _).trans (exp_le_exp.mpr ?_)
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hc := cost_pos P W y p
    have hu' : S y / cost P W y p ≤ mainWeight P W y p := by
      rw [price_large P W hp (lt_of_not_ge h)]
      exact le_max_right ..
    exact (inv_anti₀ (div_pos hs hc) hu').trans_eq (by rw [inv_div])

theorem sum_cost (hy : 1 < y) (n : ℕ) :
    ∑ p ∈ large n y, ((n.factorization p:ℝ) * cost P W y p / S y) =
      (W.z * (∑ p ∈ large n y, (n.factorization p:ℝ) * log (p:ℝ)) / log y +
        total P W y n) / S y := by
  rw [total_sum,Finset.mul_sum,Finset.sum_div,← sum_add_distrib,Finset.sum_div]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [cost_large P W hy (mem_filter.mp hp).2,point]
  ring

theorem J_cancel_at {K : ℝ} (hy : 1 < y) (hn : 0 < n) (hu : (n:ℝ) ≤ exp (K*y)) :
    J (mainWeight P W y) n * perturb P W y n ≤ exp (W.z * K * S y + 4*rootMass y) := by
  rw [perturb]
  refine (mul_le_mul_of_nonneg_right (J_estimate P W hy hn)
    (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp,split_sum]
  have hsmall : (∑ p ∈ small n y, exponentJ P W y n p) ≤ 4*rootMass y := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (small_sum n y) (by norm_num : (0:ℝ) ≤ 4))
    rw [Finset.mul_sum]
    exact sum_congr rfl fun p hp ↦ ite_eq_left (mem_filter.mp hp).2
  have hlarge : (∑ p ∈ large n y, exponentJ P W y n p) =
      (∑ p ∈ large n y, ((n.factorization p:ℝ) * cost P W y p / S y)) := by
    exact sum_congr rfl fun p hp ↦ ite_eq_right (not_le.mpr (mem_filter.mp hp).2)
  rw [hlarge,sum_cost P W hy,add_div]
  have hs := S_pos hy
  have hlog := log_pos hy
  have h₁ := (log_large hn y).trans ((log_le_iff_le_exp (by positivity)).mpr hu)
  have hz := W.pos
  have h₂ := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ hz.le) hlog.le) hs.le
  have he : W.z * (K*y) / log y / S y = W.z * K * S y := by
    rw [← mul_assoc,mul_div_assoc _ y,← S_sq hy]
    field_simp
  rw [he] at h₂
  linarith

theorem J_cancel (hy : 1 < y) (hn : 0 < n) (hu : (n:ℝ) ≤ exp y) :
    J (mainWeight P W y) n * perturb P W y n ≤ exp (W.z * S y + 4*rootMass y) := by
  simpa only [mul_one] using J_cancel_at P W (K := 1) hy hn (by simpa only [one_mul] using hu)

variable {ε : ℝ}

theorem rootMass_small (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, rootMass y ≤ ε*S y := by
  filter_upwards [rootMass_bound,eventually_gt_atTop 1,
    small_div_S.eventually (gt_mem_nhds (show (0:ℝ) < ε/28 by positivity))]
    with y h hy hh
  have ht := (div_lt_iff₀ (S_pos hy)).mp hh
  exact h.trans (by rw [mul_div_assoc]; linarith)

theorem firstEuler (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ {n : ℕ}, 0 < n → (n:ℝ) ≤ exp y →
      J (mainWeight P W y) n * exp (-S y * pairing (emp P y n) W) ≤ exp ((W.z+ε)*S y) := by
  filter_upwards [rootMass_small (show 0 < ε/4 by positivity),eventually_gt_atTop 1]
    with y h hy n hn hu
  rw [← perturb_eq P W hy]
  exact (J_cancel P W hy hn hu).trans (exp_le_exp.mpr (by linarith))

end
end
end ConductorCutoffs.Euler
