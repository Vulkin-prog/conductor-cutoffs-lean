module

public import ConductorCutoffs.ExamplesForm
public import ConductorCutoffs.ConductorGain

/-! # Saturating a finite Euclidean norm and choosing a reduced class -/

namespace ConductorCutoffs.Examples
open Finset FreeNumerator PrimeVariance Real
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {M Q F D : ℝ} {q n : ℕ}

theorem dual_row (hm : 0 ≤ M) (g : ℕ → ℂ) :
    ∃ α : ℕ → ℂ, l2 (box M) α ≤ √M ∧
      ‖∑ m ∈ box M, α m * g m‖^2 = M * ∑ m ∈ box M, ‖g m‖^2 := by
  let V := ∑ m ∈ box M, ‖g m‖^2
  have hv : 0 ≤ V := sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hv.eq_or_lt with he|hp
  · refine ⟨fun _ ↦ 0,by simp [l2],?_⟩
    change _ = M * V
    simp [← he]
  let a := √(M/V)
  have ha : a^2 = M/V := sq_sqrt (by positivity)
  have h (m : ℕ) : ((a:ℂ)*conj (g m)) * g m = (a:ℂ) * (↑(‖g m‖^2:ℝ)) := by
    rw [mul_assoc,mul_comm (conj _),Complex.mul_conj',Complex.ofReal_pow]
  refine ⟨fun m ↦ a * conj (g m),?_,?_⟩
  · simp only [l2,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Complex.norm_conj,← mul_sum,ha]
    change √(M/V * V) ≤ _
    rw [div_mul_cancel₀ _ hp.ne']
  · simp only [h,← mul_sum,← Complex.ofReal_sum,norm_mul,mul_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,ha]
    change M/V * V^2 = M*V
    field_simp

variable [NeZero q]

theorem class_average (hm : threshold ≤ M) (hq : 0 < Q) (hu : 0 < max F D)
    (hbox : q ∈ box Q) (hc : mass q ≤ C) (hn : n.Coprime q) :
    ∃ a : (ZMod q)ˣ, δ^4 * M * max F D * ((reps Q (max F D) q).card:ℝ) ≤
      (2*Q)^2 * ∑ m ∈ box M, ‖kernel q (rep a) F D m n‖^2 := by
  let A (a : (ZMod q)ˣ) (m : ℕ) := ‖kernel q (rep a) F D m n‖^2
  let T (a : (ZMod q)ˣ) := ∑ m ∈ box M, A a m
  have ha (a : (ZMod q)ˣ) (m : ℕ) : 0 ≤ A a m := sq_nonneg _
  have ht (a : (ZMod q)ˣ) : 0 ≤ T a := sum_nonneg fun _ _ ↦ ha _ _
  let Y := δ^3 * max F D * ((reps Q (max F D) q).card:ℝ)
  have hδ := delta_pos
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hle : (q.totient:ℝ) ≤ 2*Q :=
    (Nat.cast_le.mpr (Nat.totient_le q)).trans (le_box hq.le hbox)
  obtain ⟨a,_,he⟩ := exists_max_image univ T univ_nonempty
  refine ⟨a,?_⟩
  calc
    _ = δ*M * Y := by unfold Y; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (many_units (NeZero.pos q) hc hm) hy
    _ = ∑ _m ∈ copSet M q, Y := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ m ∈ copSet M q, (q.totient:ℝ) * ∑ b, A b m := by
      refine sum_le_sum fun m hh ↦ ?_
      unfold A
      rw [class_energy (mem_filter.mp hh).2 hn]
      exact aggregate_square hq hu
    _ ≤ ∑ m ∈ box M, (q.totient:ℝ) * ∑ b, A b m :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ ha _ _)
    _ = (q.totient:ℝ) * ∑ b, T b := by rw [← mul_sum,sum_comm]
    _ ≤ (q.totient:ℝ) * ∑ _b : (ZMod q)ˣ, T a :=
      mul_le_mul_of_nonneg_left (sum_le_sum he) (Nat.cast_nonneg _)
    _ = (q.totient:ℝ)^2 * T a := by
      rw [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul,sq,mul_assoc]
    _ ≤ (2*Q)^2 * T a :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2) (ht a)

end
end
end ConductorCutoffs.Examples
