module

public import ConductorCutoffs.DivisorDescent

/-! # A lossless common-grid bound

A positive functional supported up to U is controlled by one grid of
size at most U q^ε, with inverse-divisor exponent a ≥ 2 and 2^a ε ≥ 1.
-/

namespace ConductorCutoffs.Grids
open Finset Real
open scoped ArithmeticFunction.vonMangoldt

@[expose] public section
noncomputable section

variable {a q : ℕ} {ε U G : ℝ} {F : ℕ → ℝ}

theorem mean_bound (hq : 1 < q)
    (h : log q * load F a q ≤ ∑ t ∈ q.divisors, Λ t * load F a (q/t))
    (hG : ∀ t ∈ q.divisors, 1 < t → load F a (q/t) ≤ G) :
    load F a q ≤ G := by
  apply le_of_mul_le_mul_left _ (log_pos (Nat.one_lt_cast.mpr hq))
  refine h.trans ?_
  conv_rhs => rw [← ArithmeticFunction.vonMangoldt_sum, sum_mul]
  refine sum_le_sum fun t ht ↦ ?_
  by_cases he : t = 1
  · simp [he]
  have hp := Nat.pos_of_mem_divisors ht
  exact mul_le_mul_of_nonneg_left (hG t ht (by omega)) ArithmeticFunction.vonMangoldt_nonneg

theorem cover_bound (hq : 0 < q) (hε : 0 ≤ ε) (ha : 2 ≤ a) (hx : 1 ≤ 2^a * ε)
    (hU : 1 ≤ U) (hn : ∀ d ∈ q.divisors, 0 ≤ F d)
    (hu : ∀ d ∈ q.divisors, F d ≠ 0 → (d:ℝ) ≤ U)
    (hg : ∀ l ∈ q.divisors, (l:ℝ) ≤ U * (q:ℝ)^ε → ∑ d ∈ l.divisors, F d ≤ G) :
    load F a q ≤ G := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases h : (q:ℝ) ≤ U * (q:ℝ)^ε
    · refine le_trans (sum_le_sum fun d hd ↦ mul_le_of_le_one_right
        (hn d hd) (discount_le _ (div_pos hd))) (hg q
          (Nat.mem_divisors.mpr ⟨dvd_refl q,hq.ne'⟩) h)
    have hq' : 1 < q := by
      by_contra! hle
      have hh : q = 1 := by omega
      simp [hh,hU] at h
    refine mean_bound hq' (mean_value ha hx (lt_of_not_ge h) hn hu) ?_
    intro t ht ht'
    have hsub := Nat.divisors_subset_of_dvd hq.ne'
      (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors ht))
    refine ih (q/t) (Nat.div_lt_self hq ht') (div_pos ht)
      (fun _ hd ↦ hn _ (hsub hd)) (fun _ hd ↦ hu _ (hsub hd)) ?_
    intro l hl hle
    exact hg l (hsub hl) (hle.trans <| mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) (Nat.cast_le.mpr (Nat.div_le_self q t)) hε)
      (zero_le_one.trans hU))

/-- The ceiling in the printed lemma satisfies the weaker requirements. -/
theorem ceiling_ok (hε : 0 < ε) (he : ε < 1) :
    2 ≤ ⌈4/ε⌉₊ ∧ 1 ≤ 2^⌈4/ε⌉₊ * ε := by
  have hh : 4 ≤ (⌈4/ε⌉₊:ℝ) * ε := (div_le_iff₀ hε).mp (Nat.le_ceil _)
  have hc : (⌈4/ε⌉₊:ℝ) ≤ (2:ℝ)^⌈4/ε⌉₊ := by
    exact_mod_cast (Nat.lt_two_pow_self (n := ⌈4/ε⌉₊)).le
  constructor
  · apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    nlinarith
  · exact (by linarith : 1 ≤ (⌈4/ε⌉₊:ℝ) * ε).trans (mul_le_mul_of_nonneg_right hc hε.le)

end
end
end ConductorCutoffs.Grids
