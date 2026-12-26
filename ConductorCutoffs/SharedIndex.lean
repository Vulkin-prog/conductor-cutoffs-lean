module

public import ConductorCutoffs.Representations

/-! # A single index for the two large-cutoff examples

Average over all n in the dyadic interval before fixing the
coefficient vector. This removes primality conditions on n.
-/

namespace ConductorCutoffs.Examples
open Finset FreeNumerator

@[expose] public section
noncomputable section

def count (Q U : ℝ) (n q : ℕ) :=
  if n.Coprime q then (reps Q U q).card else 0

variable {Q U N : ℝ} {n q : ℕ}

theorem count_pos (hq : 0 < Q) (hu : 0 < U) (h : 0 < count Q U n q) :
    n.Coprime q ∧ count Q U n q = (reps Q U q).card ∧
    q ∈ box Q ∧ 2 ∣ q ∧ mass q ≤ C := by
  rw [count] at h
  split at h
  · next hn =>
    obtain ⟨r,hr⟩ := card_pos.mp h
    obtain ⟨_,_,_,_,_,hh,ht,_,hc⟩ := mem_reps hq hu hr
    exact ⟨hn,ite_eq_left hn,hh,ht,hc⟩
  · exact (lt_irrefl _ h).elim

theorem count_bound (hq : 0 < Q) (hu : 0 < U) (hn : threshold ≤ N) (q : ℕ) :
    δ*N * ((reps Q U q).card:ℝ) ≤ ∑ n ∈ box N, (count Q U n q:ℝ) := by
  simp only [count,Nat.cast_ite,Nat.cast_zero]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rcases (reps Q U q).eq_empty_or_nonempty with h|⟨r,hr⟩
  · simp [h]
  obtain ⟨_,_,_,_,_,hh,_,_,hc⟩ := mem_reps hq hu hr
  exact mul_le_mul_of_nonneg_right (many_units (pos_box hh) hc hn) (Nat.cast_nonneg _)

/-- The same n works after summing over all the moduli. -/
theorem shared_index (hu : 100 ≤ U) (huq : U ≤ Q) (hn : threshold ≤ N) :
    ∃ n ∈ box N, δ*Q/192 ≤ ∑ q ∈ box Q, (count Q U n q : ℝ) := by
  have hp := threshold_pos.trans_le hn
  have hd := delta_pos
  have hup : 0 < U := by linarith
  have hq := hup.trans_le huq
  have he : (box N).Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    (lt_of_lt_of_le (by positivity) (half_box (by linarith [enough_size] : 1/2 ≤ N))))
  refine exists_le_of_sum_le (f := fun _ ↦ δ*Q/192) he ?_
  calc
    _ = ((box N).card : ℝ) * (δ*Q/192) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 2*N * (δ*Q/192) := mul_le_mul_of_nonneg_right (card_box hp.le) (by positivity)
    _ = δ*N * (Q/96) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (reps_count hu huq) (by positivity : 0 ≤ δ*N)
    _ = ∑ q ∈ box Q, δ*N * ((reps Q U q).card:ℝ) := mul_sum ..
    _ ≤ ∑ q ∈ box Q, ∑ n ∈ box N, (count Q U n q:ℝ) := sum_le_sum fun q _ ↦ count_bound hq hup hn q
    _ = _ := sum_comm

end
end
end ConductorCutoffs.Examples
