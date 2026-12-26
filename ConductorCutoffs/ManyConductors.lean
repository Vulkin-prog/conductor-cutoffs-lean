module

public import ConductorCutoffs.MaximalRow

/-! # A single modulus inequality and the U over N example -/

namespace ConductorCutoffs.Examples
open Finset FreeNumerator PrimeVariance Real
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open FreeNumerator.Conduct

/-- Conditions for the three examples. -/
structure Large (X M N Q F D : ℝ) : Prop extends Parameters X M N Q F D where
  mlarge : threshold ≤ M
  nlarge : threshold ≤ N
  lowlarge : threshold ≤ min F D
  highle : max F D ≤ Q

def factor := δ^6/768

variable {X M N Q F D V : ℝ} {n q : ℕ}

theorem factor_pos : 0 < factor := by have := delta_pos; unfold factor; positivity

theorem Large.enough (b : Large X M N Q F D) : 100 ≤ max F D :=
  enough_size.trans (b.lowlarge.trans (min_le_max ..))

def Attains (X M N Q F D V : ℝ) :=
  ∃ z : Data, z.Ok M N Q ∧ factor * V ≤ errorMean X Q F D 2 z (full M N) ^ 2

def rowCost (Q U V : ℝ) (n q : ℕ) := δ^4/4 * V * (count Q U n q:ℝ)

theorem many (b : Large X M N Q F D) (hv : 0 < V)
    (h : ∀ n ∈ box N, ∀ q ∈ box Q, 0 < count Q (max F D) n q →
      ∃ (c : ℕ) (α : ℕ → ℂ), c.Coprime q ∧ l2 (box M) α ≤ √M ∧
        rowCost Q (max F D) V n q ≤ (Q/X*‖form M N F D q c α (spike N n)‖)^2) :
    Attains X M N Q F D V := by
  obtain ⟨n,hn,hs⟩ := shared_index b.enough b.highle b.nlarge
  have hp := b.qp
  have hd := delta_pos
  have hw (q : ℕ) (hq : q ∈ box Q) (hh : 0 < rowCost Q (max F D) V n q) :
      ∃ (c : ℕ) (α : ℕ → ℂ), c.Coprime q ∧ l2 (box M) α ≤ √M ∧
        rowCost Q (max F D) V n q ≤ (Q/X*‖form M N F D q c α (spike N n)‖)^2 := by
    refine h n hn q hq (Nat.pos_of_ne_zero fun he ↦ ?_)
    simp [rowCost,he] at hh
  obtain ⟨z,hz,_,he⟩ := assemble b.toParameters (spike_ok b.np.le hn).le
    (rowCost Q (max F D) V n) hw
  refine ⟨z,hz,le_trans ?_ he⟩
  unfold rowCost
  rw [← mul_sum,le_div_iff₀ hp]
  calc
    _ ≤ δ^5/768 * V * Q := by
      unfold factor
      gcongr ?_ / 768 * V * Q
      exact pow_le_pow_of_le_one hd.le (by linarith [delta_le]) (by decide : 5 ≤ 6)
    _ = δ^4/4 * V * (δ*Q/192) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

theorem first_row (b : Large X M N Q F D) (h : 0 < count Q (max F D) n q)
    (hn : n ∈ box N) :
    ∃ (c : ℕ) (α : ℕ → ℂ), c.Coprime q ∧ l2 (box M) α ≤ √M ∧
      rowCost Q (max F D) (max F D / N) n q ≤
        (Q/X*‖form M N F D q c α (spike N n)‖)^2 := by
  obtain ⟨hc,he,hq,_,ht⟩ := count_pos b.qp b.high h
  let : NeZero q := ⟨(pos_box hq).ne'⟩
  obtain ⟨a,hs⟩ := class_average b.mlarge b.qp b.high hq ht hc
  obtain ⟨α,ha,hh⟩ := dual_row b.mp.le (fun m ↦ kernel q (rep a) F D m n)
  refine ⟨a.val.val,α,ZMod.val_coe_unit_coprime a,ha,?_⟩
  rw [rowCost,he,mul_pow,spike_form b.np.le hn]
  change _ ≤ (Q/X)^2 * (N * ‖∑ m ∈ box M, α m * kernel q (rep a) F D m n‖^2)
  rw [hh,← b.x]
  have hm := b.mp
  have hnp := b.np
  field_simp
  linarith

theorem example_middle (b : Large X M N Q F D) :
    Attains X M N Q F D (max F D / N) :=
  many b (div_pos b.high b.np) (fun _ hn _ _ h ↦ first_row b h hn)

end
end
end ConductorCutoffs.Examples
