module

public import ConductorCutoffs.SharedIndex
public import PrimeVariance.Conductors

/-! # Aggregating actual primitive characters without overlaps -/

namespace ConductorCutoffs.Examples
open Finset FreeNumerator PrimeVariance Real
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {Q U F D : ℝ} {q : ℕ} [NeZero q]

theorem sum_by_conductor (g : ℕ → ℝ) :
    ∑ χ : DC q, g χ.conductor =
      ∑ r ∈ q.divisors, ((primitive r).card:ℝ) * g r := by
  rw [sum_conductors (fun χ : DC q ↦ g χ.conductor) (fun d _ ↦ g d)]
  · simp only [sum_const,nsmul_eq_mul]
  · intro d hd ψ hψ
    rw [ψ.conductor_changeLevel hd,(mem_primitive _).mp hψ]

theorem aggregate (hq : 0 < Q) (hu : 0 < max F D) {B : ℝ} (hb : 0 ≤ B)
    (g : ℕ → ℝ) (hg : ∀ r ∈ q.divisors, 0 ≤ g r)
    (h : ∀ r ∈ reps Q (max F D) q, δ ≤ |multiplier q F D r| → B ≤ g r) :
    ((reps Q (max F D) q).card:ℝ) * (δ * max F D * B) ≤
      ∑ χ : DC q, g χ.conductor := by
  rw [sum_by_conductor]
  have hs : reps Q (max F D) q ⊆ q.divisors := by
    intro r hr
    exact Nat.mem_divisors.mpr ⟨(rep_gain hq hu hr).1,NeZero.ne _⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun r hr _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hg r hr)))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun r hr ↦ ?_
  obtain ⟨_,hc,hm⟩ := rep_gain hq hu hr
  exact mul_le_mul hc (h r hr hm) hb (Nat.cast_nonneg _)

theorem aggregate_square (hq : 0 < Q) (hu : 0 < max F D) :
    δ^3 * max F D * ((reps Q (max F D) q).card:ℝ) ≤
      ∑ χ : DC q, |multiplier q F D χ.conductor|^2 := by
  have he := aggregate (q := q) hq hu (sq_nonneg δ)
    (fun r ↦ |multiplier q F D r|^2) (fun _ _ ↦ sq_nonneg _) (fun _ _ h ↦
      pow_le_pow_left₀ delta_pos.le h 2)
  exact le_trans (le_of_eq (by ring)) he

theorem aggregate_aligned (hq : 0 < Q) (hu : 0 < max F D) (hd : D ≤ F) :
    δ^2 * max F D * ((reps Q (max F D) q).card:ℝ) ≤
      -(∑ χ : DC q, multiplier q F D χ.conductor) := by
  have he := aggregate (q := q) hq hu delta_pos.le
    (fun r ↦ -multiplier q F D r)
    (fun _ hr ↦ neg_nonneg.mpr (nonpos (NeZero.pos _) (Nat.dvd_of_mem_divisors hr) hd))
    (fun _ hr h ↦ (abs_of_nonpos (nonpos (NeZero.pos _) (rep_gain hq hu hr).1 hd)) ▸ h)
  rw [sum_neg_distrib] at he
  exact le_trans (le_of_eq (by ring)) he

end
end
end ConductorCutoffs.Examples
