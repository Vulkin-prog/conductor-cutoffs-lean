module

public import ConductorCutoffs.InductionSieve

/-! # The polylogarithmic cost of fixed divisor powers -/

namespace ConductorCutoffs.Sieve
open Finset FreeNumerator Real

@[expose] public section
noncomputable section

variable {a k : ℕ} {X Q N R Z : ℝ} {β : ℕ → ℂ}
    {κ : Type*} {T : Finset κ} {I : ℕ → κ → Finset ℕ}

def tau (a s : ℕ) := divisorCount s ^ a

theorem tau_nn (a s : ℕ) : 0 ≤ tau a s := pow_nonneg (divisorCount_nn _) _

theorem tau_pos (a : ℕ) {s : ℕ} (hs : 0 < s) : 0 < tau a s :=
  pow_pos (zero_lt_one.trans_le (divisorCount_one_le hs)) _

theorem tau_le {s t : ℕ} (ht : 0 < t) (hs : s ∣ t) (a : ℕ) : tau a s ≤ tau a t :=
  pow_le_pow_left₀ (divisorCount_nn _) (Nat.cast_le.mpr <| card_le_card <|
    Nat.divisors_subset_of_dvd ht.ne' hs) _

theorem tau_weight (a : ℕ) : Weight (tau a) := by
  refine ⟨fun _ ↦ tau_nn ..,fun {_ _} _ _ ↦ ?_⟩
  rw [tau,tau,tau,← mul_pow]
  exact pow_le_pow_left₀ (divisorCount_nn _) (divisorCount_submul ..) _

theorem flat : Tilt (fun _ ↦ 1) :=
  ⟨fun _ ↦ one_pos,fun _ _ ↦ (one_mul _).symm⟩

theorem E_tau {s : ℕ} (hs : 0 < s) (a : ℕ) :
    E (tau a) (fun _ ↦ 1) s ≤ tau (a+1) s := by
  have hh : localCost (fun _ ↦ 1) s ≤ divisorCount s := by
    rw [localCost_eq flat hs,divisorCount]
    simp only [inv_one,sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (card_filter_le ..)
  rw [E,tau,tau,pow_succ]
  exact mul_le_mul_of_nonneg_left hh (tau_nn a _)

theorem harm_upto (p : Logs X Z) {T : Finset ℕ} (h : T ⊆ upto (2*X)) (a : ℕ) :
    ∑ d ∈ T, harmonicTerm a d ≤ Z ^ (2^a : ℕ) := by
  have hp := p.xp
  have hx : 1 ≤ 2*X := by linarith [p.x]
  have hs : T ⊆ Icc 1 ⌊2*X⌋₊ := h.trans fun _ hd ↦ mem_Icc.mpr (mem_Ioc.mp hd)
  have hu : (1:ℝ) ≤ ⌊2*X⌋₊ := Nat.one_le_cast.mpr (Nat.le_floor (by simpa))
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ harmonicTerm_nn ..)).trans
    ((harmonic_moment ..).trans ?_)
  exact pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg hu))
    ((add_le_add_right (log_le_log (zero_lt_one.trans_le hu)
      (Nat.floor_le (by positivity))) 1).trans p.l) _

theorem D₁_tau (p : Logs X Z) (a : ℕ) :
    D₁ X (tau a) (fun _ ↦ 1) ≤ Z^(2^(a+1) : ℕ) :=
  le_trans (sum_le_sum fun _ hs ↦ div_le_div_of_nonneg_right
    (E_tau (upto_pos hs) a) (Nat.cast_nonneg _)) (harm_upto p Subset.rfl _)

theorem D₂_tau (p : Logs X Z) (hn : N ≤ X) (a : ℕ) :
    D₂ N (tau a) (fun _ ↦ 1) ≤ Z^(2^(a+1) : ℕ) := by
  refine sup'_le _ _ fun n hn' ↦ ?_
  have h : n.divisors ⊆ upto (2*X) := by
    rcases mem_insert.mp hn' with h|h
    · simp [h]
    · exact divisor_subset_upto (by linarith [p.x]) ((mem_upto
        (by linarith [p.x])).mp (upto_mono (by linarith : 2*N ≤ 2*X) h)).2
  simp only [D₂At,one_mul]
  exact le_trans (sum_le_sum fun _ hs ↦ div_le_div_of_nonneg_right
    (E_tau (Nat.pos_of_mem_divisors (mem_filter.mp hs).1) a) (Nat.cast_nonneg _))
      (harm_upto p ((filter_subset ..).trans h) _)

end
end
end ConductorCutoffs.Sieve
