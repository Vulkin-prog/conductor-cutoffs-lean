module

public import ConductorCutoffs.Spikes

/-! # The U squared over X example with nonunits retained -/

namespace ConductorCutoffs.Examples
open Finset FreeNumerator PrimeVariance Real
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {X M N Q F D : ℝ} {n q m : ℕ}

theorem spike_class (b : Large X M N Q F D) (h : 0 < count Q (max F D) n q) :
    ∃ c : ℕ, c.Coprime q ∧ ∃ m ∈ box M,
      δ^2 * max F D * (count Q (max F D) n q:ℝ) ≤ 2*Q * ‖kernel q c F D m n‖ := by
  obtain ⟨hn,he,hq,ht,hc⟩ := count_pos b.qp b.high h
  let : NeZero q := ⟨(pos_box hq).ne'⟩
  rw [he]
  rcases le_total D F with hd|hd
  · obtain ⟨m,hm,hu⟩ := some_unit (pos_box hq) hc b.mlarge
    exact ⟨m*n,hu.mul_left hn,m,hm,aligned_lower b.qp b.high hd hq hu hn⟩
  · obtain ⟨j,hj⟩ := even_spike b.m
    rw [max_eq_right hd]
    exact ⟨_,near_unit (pos_box hq) hn j,_,hj,
      near_lower b.qp (zero_lt_one.trans_le b.d) hq ht hn j F⟩

theorem two_spikes (b : Parameters X M N Q F D) (hn : n ∈ box N) (hm : m ∈ box M)
    (q c : ℕ) :
    ‖form M N F D q c (spike M m) (spike N n)‖^2 = X * ‖kernel q c F D m n‖^2 := by
  rw [spike_form b.np.le hn]
  simp only [spike,ite_mul,zero_mul,sum_ite_eq',hm,ite_true,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,sq_sqrt b.mp.le]
  rw [← mul_assoc,mul_comm N,b.x]

theorem second_row (b : Large X M N Q F D) (h : 0 < count Q (max F D) n q)
    (hn : n ∈ box N) :
    ∃ (c : ℕ) (α : ℕ → ℂ), c.Coprime q ∧ l2 (box M) α ≤ √M ∧
      rowCost Q (max F D) ((max F D)^2 / X) n q ≤
        (Q/X*‖form M N F D q c α (spike N n)‖)^2 := by
  obtain ⟨c,hc,m,hm,he⟩ := spike_class b h
  refine ⟨c,spike M m,hc,(spike_ok b.mp.le hm).le,?_⟩
  rw [mul_pow,two_spikes b.toParameters hn hm,rowCost]
  have hx := b.xp
  have hh := b.high
  have hp := delta_pos
  have ht := pow_le_pow_left₀ (by positivity) he 2
  have hk : 1 ≤ (count Q (max F D) n q:ℝ) := Nat.one_le_cast.mpr h
  calc
    _ ≤ δ^4/4 * ((max F D)^2/X) * (count Q (max F D) n q:ℝ)^2 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ hk (by decide)) (by positivity)
    _ ≤ _ := by field_simp; linarith

theorem example_last (b : Large X M N Q F D) :
    Attains X M N Q F D ((max F D)^2 / X) :=
  many b (div_pos (sq_pos_of_pos b.high) b.xp) (fun _ hn _ _ h ↦ second_row b h hn)

end
end
end ConductorCutoffs.Examples
