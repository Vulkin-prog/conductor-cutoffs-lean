module

public import ConductorCutoffs.EulerFactors

/-! # The second induction cost is subexponential in S -/

namespace ConductorCutoffs.Euler
open Finset Filter Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Primes FreeNumerator

variable {W v : ℕ → ℝ} {a b p n : ℕ} {A : ℕ → Prop} [DecidablePred A]
    {y N K ε : ℝ}

theorem Conditions.factor_upper (H : Conditions A W v Z) (hp : p.Prime) :
    factor A W v Z p ≤ 16/√(p:ℝ) := by
  have hn := (Nat.cast_pos (α := ℝ)).mpr hp.pos
  have hv := H.tilt.pos hp.pos
  have hw := H.w.pos hp.pos
  have hz := H.z.pos hp.pos
  by_cases ha : A p
  · rw [factor_prime H.w hp _ _ ha]
    have hl := H.large p hp
    have hu : W p + 2 + (W p)⁻¹ ≤ 4*W p := by linarith [(inv_le_one₀ hw).mpr hl]
    have hZ : 1 + (Z p)⁻¹ ≤ 2 := by linarith [(inv_le_one₀ hz).mpr (H.aux p hp)]
    have hq : W p*v p/p ≤ 2/√(p:ℝ) := by
      rw [← sq_le_sq₀ (by positivity) (by positivity),div_pow (2:ℝ),sq_sqrt hn.le]
      rw [show (2:ℝ)^2 = 4 by norm_num]
      exact H.small p hp
    calc
      _ ≤ 4*W p*v p*2/p := by gcongr
      _ = 8*(W p*v p/p) := by ring
      _ ≤ 8*(2/√(p:ℝ)) := mul_le_mul_of_nonneg_left hq (by norm_num)
      _ = _ := by ring
  · rw [factor,E,induced,ite_eq_right ha,zero_mul,zero_div]
    positivity

theorem Conditions.D₂_upper (H : Conditions A W v Z) (hy : 3 ≤ y)
    (hu : 2*N ≤ exp (K*y)) (hr : rootMass y ≤ 28*√y/log y) :
    D₂ N (induced A W v) Z ≤ exp (16*(56+2*K)*S y/L y) := by
  rw [D₂]
  refine sup'_le _ _ (fun n hn ↦ ?_)
  rcases mem_insert.mp hn with rfl|hn
  · simpa [D₂At] using (exp_pos (16*(56+2*K)*S y/L y)).le
  have hp := upto_pos hn
  have hl : log (n:ℝ) ≤ K*y := (Real.log_le_iff_le_exp (by positivity)).mpr
    ((Nat.le_floor_iff' hp.ne').mp (mem_Ioc.mp hn).2 |>.trans hu)
  refine (H.D₂_at hp).trans (exp_le_exp.mpr ?_)
  calc
    _ ≤ 16 * ∑ p ∈ n.primeFactors, Z p / √(p:ℝ) := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun p h ↦ ?_
      have hpr := Nat.prime_of_mem_primeFactors h
      exact (mul_le_mul_of_nonneg_left (H.factor_upper hpr) (H.z.pos hpr.pos).le).trans_eq (by ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (sum_Z hp hy hl hr) (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by ring)

/-- Uniform in the admissible support and in all weights satisfying the
pointwise prime-power hypotheses. -/
theorem D₂_uniform (K : ℝ) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ {N : ℝ}, 2*N ≤ exp (K*y) →
      ∀ {A : ℕ → Prop} [DecidablePred A] {W v : ℕ → ℝ}, Conditions A W v Z →
        D₂ N (induced A W v) Z ≤ exp (ε*S y) := by
  have h := (tendsto_const_nhds (x := 16*(56+2*K))).div_atTop L_top
  filter_upwards [h.eventually (gt_mem_nhds he),eventually_ge_atTop 3,rootMass_bound]
    with y hy hh hr N hN A _ W v H
  exact (H.D₂_upper hh hN hr).trans (exp_le_exp.mpr (by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hy.le (S_pos (by linarith)).le))

end
end
end ConductorCutoffs.Euler
