module

public import ConductorCutoffs.PrimePrice

/-! # The full series in the prime integral of §5 -/

namespace ConductorCutoffs.Primes
open MeasureTheory Real Filter Finset
open scoped ENNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Profiles

def piece {z : ℝ} (P : Set ℕ) (W : Profiles.Weight z) (y : ℝ) (p : ℕ) :=
  if y < p ∧ p ∈ P then inverse W (point y p)/(p:ℝ) else 0

variable {ι : Type*} {P : Set ℕ} {y b z : ℝ}

theorem piece_nonneg (P : Set ℕ) (W : Profiles.Weight z) (y : ℝ) : 0 ≤ piece P W y := by
  intro p
  apply ite_nonneg
  · exact div_nonneg (inverse_pos W _).le (Nat.cast_nonneg _)
  · exact le_rfl

theorem window_piece (W : Profiles.Weight z) (hy : 1 < y) (P : Set ℕ) (B : ℝ) :
    (∑ p ∈ window P y 1 B, piece P W y p) = sample P y 1 B (inverse W) := by
  refine sum_congr rfl fun p hp ↦ ?_
  obtain ⟨hl,_,h⟩ := (mem_window (zero_lt_one.trans hy)).mp hp
  rw [rpow_one] at hl
  rw [piece,ite_eq_left (And.intro hl h)]

theorem majorizing_window (W : Profiles.Weight z) (hy : 1 < y) (P : Set ℕ) (s : Finset ℕ) :
    ∃ B, (∑ p ∈ s, piece P W y p) ≤ sample P y 1 B (inverse W) := by
  obtain ⟨n,hn⟩ := s.exists_nat_subset_range
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hy).eventually
    (eventually_ge_atTop (n:ℝ))).exists
  refine ⟨(k:ℝ),?_⟩
  rw [← window_piece W hy]
  simp only [piece,← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hs,hp'⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨(mem_window (zero_lt_one.trans hy)).mpr ⟨?_,?_,hp'.2⟩,hp'⟩
    · rw [rpow_one]
      exact hp'.1
    · rw [rpow_natCast]
      exact le_trans (Nat.cast_le.mpr (mem_range.mp (hn hs)).le) hk
  · exact fun _ _ _ ↦ div_nonneg (inverse_pos _ _).le (Nat.cast_nonneg _)

theorem Density.series_control (hp : Density P b) (hb : 0 ≤ b) (W : Profiles.Weight z)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, Summable (piece P W y) ∧
      |(∑' p, piece P W y p) - price b z W.w| ≤ ε := by
  obtain ⟨D,hD,hg⟩ := inverse_upper W
  obtain ⟨A,_,h⟩ := hp.moving_estimate hb (fun x _ ↦ (inverse_pos W x).le)
    hg hD.le (inverse_cont W).continuousOn (price_limit b W) he
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with y hy hy'
  have hu (s : Finset ℕ) : ∑ p ∈ s, piece P W y p ≤ price b z W.w+ε := by
    obtain ⟨B,hB⟩ := majorizing_window W hy' P s
    exact hB.trans (hy.1 B)
  have hs := summable_of_sum_le (piece_nonneg P W y) hu
  refine ⟨hs,abs_le.mpr ⟨?_,?_⟩⟩
  · have hh := hs.sum_le_tsum (window P y 1 A) (fun p _ ↦ piece_nonneg P W y p)
    rw [window_piece W hy'] at hh
    linarith [hy.2 A le_rfl]
  · linarith [hs.tsum_le_of_sum_le hu]

theorem Density.series_limit (hp : Density P b) (hb : 0 ≤ b) (W : Profiles.Weight z) :
    Tendsto (fun y ↦ ∑' p, piece P W y p) atTop (𝓝 (price b z W.w)) := by
  refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
  filter_upwards [hp.series_control hb W (half_pos he)] with y hy
  rw [Real.dist_eq]
  exact hy.2.trans_lt (half_lt_self he)

/-- Equation (int-primes), with the sum over all primes above y. -/
theorem prime_integral [Fintype ι] (P : Classes ι) (W : Trial ι) :
    Tendsto (fun y ↦ ∑ j, ∑' p, piece (P.primes j) (W.tests j) y p)
      atTop (𝓝 (I P.b W)) :=
  tendsto_finsetSum _ fun j _ ↦ (P.density j).series_limit (P.pos j).le _

end
end
end ConductorCutoffs.Primes
