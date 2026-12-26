module

public import ConductorCutoffs.PrimeUniform

/-! # Uniform reciprocal-prime majorants up to a power of V -/

namespace ConductorCutoffs.Primes
open MeasureTheory Real Filter Finset
open scoped ENNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

def harmonic (x : ℝ) := ∑ p ∈ Nat.primesLE ⌊x⌋₊, 1/(p:ℝ)

variable {a b : ℝ}

theorem harmonic_mono : Monotone harmonic :=
  fun _ _ hab ↦ sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono (Nat.floor_mono hab))
    (fun _ _ _ ↦ by positivity)

theorem harmonic_sub (ha : 0 ≤ a) (hab : a ≤ b) :
    harmonic b - harmonic a = sumInv {p : ℕ | p.Prime} a b := by
  have he : Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊ =
      between {p : ℕ | p.Prime} a b := by
    ext p
    rw [mem_between ha (ha.trans hab),Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE,
      Nat.le_floor_iff ha,Nat.le_floor_iff (ha.trans hab)]
    simp only [Set.mem_ofPred_eq]
    grind
  unfold harmonic sumInv
  rw [← sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono hab)),he]

theorem harmonic_bound : ∀ᶠ x in atTop, harmonic x ≤ 3*log (log x) := by
  obtain ⟨a,ha,hh⟩ := ((all_density.uniform one_pos).and (eventually_gt_atTop 1)).exists
  have hu := tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [hu.eventually (eventually_ge_atTop (harmonic a + 2 - 2*log (log a))),
    eventually_ge_atTop a] with x hx hax
  have hv := (abs_le.mp (ha a x le_rfl hax)).2
  rw [← harmonic_sub (zero_lt_one.trans hh).le hax] at hv
  change harmonic a + 2 - 2*log (log a) ≤ log (log x) at hx
  linarith

theorem harmonic_power {A : ℝ} (hA : 0 < A) :
    ∀ᶠ y : ℝ in atTop, ∀ X : ℝ, X ≤ exp (A*y) → harmonic X ≤ 6*log y := by
  have h := tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hA)
  filter_upwards [h.eventually harmonic_bound,eventually_ge_atTop A] with y hy hh X hX
  have hp := hA.trans_le hh
  refine (harmonic_mono hX).trans ((show harmonic (exp (A*y)) ≤ _ from hy).trans ?_)
  rw [Function.comp_apply,id_eq,log_exp,log_mul hA.ne' hp.ne']
  linarith [log_le_log hA hh]

end
end
end ConductorCutoffs.Primes
