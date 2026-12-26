module

public import ConductorCutoffs.EulerLinear
public import ConductorCutoffs.EulerJ
public import ConductorCutoffs.PrimeHarmonic

/-! # The first induction sum on the exponential scale -/

namespace ConductorCutoffs.Euler
open Finset Filter Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Primes Profiles
variable {ι : Type*} [Fintype ι] (P : Classes ι) (W : Trial ι) {p n : ℕ} {y : ℝ}

def short (y : ℝ) (p : ℕ) := if (p:ℝ) ≤ y then 16*(1/√(p:ℝ)) else 0

theorem short_sum (y X : ℝ) :
    ∑ p ∈ Nat.primesLE ⌊X⌋₊, short y p ≤ 16*rootMass y := by
  unfold short rootMass
  rw [← sum_filter,← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ ↦ by positivity)) (by norm_num)
  intro p hp
  obtain ⟨hl,hu⟩ := mem_filter.mp hp
  exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hu,(Nat.mem_primesLE.mp hl).2⟩

theorem linear_cost {v : ℕ → ℝ} (hy : 1 < y) (hv : Perturbation W y v)
    (H : Conditions P.admissible (mainWeight P W y) v Z) (hp : p.Prime) :
    factor P.admissible (mainWeight P W y) v Z p + 1536/p ≤
      short y p + slack W y * (1540*(1/p) + S y * bill P W y p) := by
  have hn := (Nat.cast_pos (α := ℝ)).mpr hp.pos
  have hs := S_pos hy
  have hb := bill_nn P W y p
  have hl := slack_ge W hy
  have ha : factor P.admissible (mainWeight P W y) v Z p ≤
      short y p + slack W y * (4/p + S y * bill P W y p) := by
    rcases le_or_gt (p:ℝ) y with h|h
    · rw [short,ite_eq_left h,← mul_div_assoc,mul_one]
      exact (H.factor_upper hp).trans (le_add_of_nonneg_right
        (mul_nonneg (zero_le_one.trans hl) (by positivity)))
    rw [short,ite_eq_right (not_le.mpr h),zero_add]
    exact factor_large P W hy hv hp h
  have he := le_mul_of_one_le_left (show 0 ≤ (1536:ℝ)/p by positivity) hl
  exact (add_le_add ha he).trans_eq (by ring)

theorem D₁_estimate :
    ∀ᶠ y : ℝ in atTop, ∀ {v : ℕ → ℝ}, Perturbation W y v → ∀ X : ℝ,
      D₁ X (induced P.admissible (mainWeight P W y) v) Z ≤
        exp (16*rootMass y + slack W y * (1540*harmonic (2*X) + S y*series P W y)) := by
  filter_upwards [uniform_conditions P W,bill_le P W,eventually_gt_atTop 1]
    with y h hbill hy v hv X
  have H := h hv
  refine (H.D₁_bound X).trans (exp_le_exp.mpr ?_)
  refine (sum_le_sum (fun p hp ↦ linear_cost P W hy hv H (Nat.mem_primesLE.mp hp).2)).trans ?_
  rw [sum_add_distrib,← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  exact add_le_add (short_sum y (2*X)) (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left (hbill _) (S_pos hy).le) _)
    (zero_le_one.trans (slack_ge W hy)))

open scoped Topology in
theorem D₁_limit :
    Tendsto (fun y ↦ 448*((√y/log y)/S y) +
      slack W y * (9240 * (log y / S y) + series P W y)) atTop (𝓝 (I P.b W)) := by
  simpa [series] using (small_div_S.const_mul 448).add
    ((slack_limit W).mul ((log_div_S.const_mul 9240).add (prime_integral P W)))

variable {K ε : ℝ}

theorem D₁_uniform (hk : 0 < K) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ {v : ℕ → ℝ}, Perturbation W y v →
      ∀ {X : ℝ}, 2*X ≤ exp (K*y) →
      D₁ X (induced P.admissible (mainWeight P W y) v) Z ≤
        exp ((I P.b W + ε)*S y) := by
  filter_upwards [D₁_estimate P W,rootMass_bound,harmonic_power hk,eventually_gt_atTop 1,
    (D₁_limit P W).eventually (gt_mem_nhds (lt_add_of_pos_right (I P.b W) he))]
    with y H hr hh hy hl v hv X hx
  have hs := S_pos hy
  have hu := zero_lt_one.trans_le (slack_ge W hy)
  refine (H hv X).trans (exp_le_exp.mpr ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 16))
    (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
      (hh _ hx) (by norm_num : (0:ℝ) ≤ 1540)) _) hu.le)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right hl.le hs.le)
  apply le_of_eq
  field_simp
  ring

end
end
end ConductorCutoffs.Euler
