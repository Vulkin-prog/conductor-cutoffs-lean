module

public import ConductorCutoffs.EulerConditions

/-! # First-degree terms of the prime product above the moving threshold -/

namespace ConductorCutoffs.Euler
open Finset Filter Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Primes Profiles
variable {ι : Type*} [Fintype ι] (P : Classes ι) (W : Trial ι) {p n : ℕ} {y : ℝ}

def slack (y : ℝ) := exp (allowance W / S y) * (1+(L y)⁻¹)

theorem slack_ge (hy : 1 < y) : 1 ≤ slack W y :=
  one_le_mul_of_one_le_of_one_le
    (one_le_exp_iff.mpr (div_nonneg (allowance_nn W) (S_pos hy).le))
    (le_add_of_nonneg_right (inv_nonneg.mpr (L_pos hy).le))

open scoped Topology in
theorem slack_limit : Tendsto (slack W) atTop (𝓝 1) := by
  unfold slack
  simpa using (perturb_limit W).mul
    ((tendsto_const_nhds (x := (1:ℝ))).add (tendsto_inv_atTop_zero.comp L_top))

def bill (y : ℝ) (p : ℕ) := ∑ j, piece (P.primes j) (W.tests j) y p

def series (y : ℝ) := ∑ j, ∑' p, piece (P.primes j) (W.tests j) y p

theorem bill_nn (y : ℝ) (p : ℕ) : 0 ≤ bill P W y p :=
  sum_nonneg fun _ _ ↦ piece_nonneg _ _ _ _

theorem bill_le :
    ∀ᶠ y : ℝ in atTop, ∀ T : Finset ℕ, ∑ p ∈ T, bill P W y p ≤ series P W y := by
  have ha : ∀ᶠ y : ℝ in atTop, ∀ j, Summable (piece (P.primes j) (W.tests j) y) := by
    refine eventually_all.mpr fun j ↦ ?_
    exact ((P.density j).series_control (P.pos j).le (W.tests j) zero_lt_one).mono
      (fun _ h ↦ h.1)
  filter_upwards [ha] with y hy T
  unfold bill series
  rw [Finset.sum_comm]
  exact sum_le_sum fun j _ ↦ (hy j).sum_le_tsum T fun _ _ ↦ piece_nonneg _ _ _ _

variable {v : ℕ → ℝ}

theorem factor_large (hy : 1 < y) (hv : Perturbation W y v)
    (hp : p.Prime) (h : y < p) :
    factor P.admissible (mainWeight P W y) v Z p ≤
      slack W y * (4/p + S y * bill P W y p) := by
  have hw := main_tilt P W y
  have hw' := hw.pos hp.pos
  have hn := (Nat.cast_pos (α := ℝ)).mpr hp.pos
  have hs := S_pos hy
  have hh := (zero_lt_one.trans_le (slack_ge W hy))
  have hb := bill_nn P W y p
  by_cases ha : P.admissible p
  · rw [factor_prime hw hp _ _ ha]
    obtain ⟨j,hj⟩ := (P.prime_iff hp).mp ha
    have hu : inverse (W.tests j) (point y p) / p ≤ bill P W y p := by
      have ht := single_le_sum (f := fun i ↦ piece (P.primes i) (W.tests i) y p)
        (fun i _ ↦ piece_nonneg _ _ _ _) (mem_univ j)
      rw [piece,ite_eq_left ⟨h,hj⟩] at ht
      exact ht
    have hw1 := (inv_le_one₀ hw').mpr (price_ge P W y p hp)
    have hw2 : mainWeight P W y p ≤ 1 + S y * inverse (W.tests j) (point y p) := by
      rw [price_large P W hp h,← inv_cost P W hj,div_eq_mul_inv]
      have := cost_pos P W y p
      exact max_le (by exact le_add_of_nonneg_right (by positivity)) (by linarith)
    have hz : 1+(Z p)⁻¹ ≤ 1+(L y)⁻¹ := by
      rw [Z_prime hp]
      exact add_le_add_right (inv_anti₀ (L_pos hy)
        (L_mono (zero_lt_one.trans hy) (by linarith))) 1
    have hv' := hv.tilt.pos hp.pos
    have hz' := Z_tilt.pos hp.pos
    have hw3 : mainWeight P W y p + 2 + (mainWeight P W y p)⁻¹ ≤
        4 + S y * inverse (W.tests j) (point y p) := by linarith
    have hvb := hv.bound p hp
    have hi := inverse_pos (W.tests j) (point y p)
    have hl := L_pos hy
    calc
      _ ≤ (4 + S y * inverse (W.tests j) (point y p)) * exp (allowance W / S y) *
          (1+(L y)⁻¹)/p := by gcongr
      _ = slack W y * (4/p + S y*(inverse (W.tests j) (point y p)/p)) := by
        unfold slack
        ring
      _ ≤ _ := by gcongr
  · rw [factor,E,induced,ite_eq_right ha,zero_mul,zero_div]
    positivity

end
end
end ConductorCutoffs.Euler
