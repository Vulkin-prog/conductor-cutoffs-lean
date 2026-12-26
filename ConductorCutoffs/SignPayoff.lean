module

public import ConductorCutoffs.SignDual

/-! # A global bound for the linear test and removal of exceptional signs -/

namespace ConductorCutoffs.Signs
open Real Finset Filter ArithmeticFunction PrimeVariance
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {d e f g j k l m n p q r x z : ℕ} {a : ℤ} {X Y M N V Q D : ℝ}
open FreeNumerator Resonator Primes
variable {F G : ℕ → ℝ} {y B θ σ η K c A r' : ℝ} {s : Finset ℕ} {γ : ℕ → ℝ}
variable {ι : Type*} {P : Classes ι}
variable {L T : Finset ℕ} {u v w δ ε ρ κ : ℝ} {a₀ : ℕ}
variable {b : System y} {ξ : ℝ}
open Cube
variable {R : ℕ → ℕ → ℕ → ℝ} {β : ℕ → ℝ} {ω τ : Sample}
variable {ζ : ℝ}
variable {α : ℕ → ℝ}
variable {J : Finset ℕ} {u₁ v₁ : ℕ → ℝ} {w₁ W₁ : ℝ} {p' : ℝ}
variable {wgt Z Y₁ : ℕ → ℝ} {a₁ a₂ : ℝ}
variable {p₀ : ℝ}

structure Range (b : System y) (T : Finset ℕ) (Q : ℝ) : Prop where
  low : 1 ≤ Q
  high : Q ≤ b.M*b.N
  subset : T ⊆ box Q
  cop : ∀ q ∈ T, q.Coprime b.a.natAbs

theorem Range.pos (h : Range b T Q) : 0 < Q := zero_lt_one.trans_le h.low

theorem Frame.product (h : Frame P θ κ c b) : b.M*b.N ≤ exp (4*y) := by
  rw [h.N_eq,show 4*y=2*y+2*y by ring,exp_add]
  exact mul_le_mul_of_nonneg_right h.top (exp_pos _).le

theorem Frame.pairing_bound (h : Frame P θ κ c b) [NeZero q] (ha : q.Coprime b.a.natAbs)
    (hα : ∀ m ∈ box b.M, |α m| ≤ 1) (hβ : ∀ n ∈ box b.N, |β n| ≤ exp (3*y)) :
    ‖pairing b q α β‖ ≤ 8*exp (3*y)*(b.M*b.N) := by
  have hm := h.mp
  have hn := h.np
  have he (n : ℕ) : ‖∑ m ∈ box b.M, (α m:ℂ)*kernel q b.a (exp y) (exp y) m n‖ ≤ 4*b.M := by
    refine le_trans (norm_sum_le_of_le _ (n := fun _ ↦ 2) fun m h' ↦ ?_) ?_
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hα m h')).trans (kernel_bound ha m n _)
    rw [sum_const,nsmul_eq_mul]
    linarith [card_box hm.le]
  refine le_trans (norm_sum_le_of_le _ (n := fun _ ↦ exp (3*y)*(4*b.M)) ?_) ?_
  · intro n h'
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hβ n h') (he n) (norm_nonneg _) (exp_pos _).le
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (card_box hn.le) (by positivity)).trans_eq (by ring)

theorem Dual.score_bound (w : Dual T Q wgt) (h : Frame P θ κ c b) (R : Range b T Q)
    (hα : ∀ m ∈ box b.M, |α m| ≤ 1) (hβ : ∀ n ∈ box b.N, |β n| ≤ exp (3*y)) :
    score b T Q wgt α β ≤ exp (12*y) := by
  have hx := mul_pos h.mp h.np
  have hs (q : ℕ) (hq : q ∈ T) : signal b Q α β q ≤ 8*exp (8*y) := by
    let : NeZero q := ⟨(pos_box (R.subset hq)).ne'⟩
    refine (mul_le_mul_of_nonneg_left (h.pairing_bound (R.cop q hq) hα hβ)
      (h.stretch_pos w.pos).le).trans ?_
    have hu : √b.M ≤ exp y := (sqrt_le_iff).mpr ⟨(exp_pos _).le,
      h.top.trans_eq (by rw [sq,← exp_add,two_mul])⟩
    rw [stretch,← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ hx.ne']
    have hv := R.high.trans h.product
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hu hv w.pos.le (exp_pos _).le)
      (by positivity : 0 ≤ 8*exp (3*y))).trans_eq (by
        rw [show 8*y=(y+4*y)+3*y by ring,exp_add,exp_add];ring)
  refine (w.mono hs).trans ((w.const (by positivity)).trans ?_)
  have hu : 24 ≤ exp (4*y) := by
    have hh : 5 ≤ exp (2*y) := by linarith [add_one_le_exp (2*y),h.ypos]
    rw [show 4*y=2*y+2*y by ring,exp_add]
    nlinarith
  rw [show 12*y=4*y+8*y by ring,exp_add]
  linarith [mul_le_mul_of_nonneg_right hu (exp_pos (8*y)).le]

theorem choose {F G : Sample → Sample → ℝ} (hs : Legal s α) (ht : Legal T β)
    (hf : ∀ x z, F x z ≤ exp (12*y)) (hg : ∀ x z, 0 ≤ G x z)
    (hh : 0 < u) (hD : E s α (fun x ↦ E T β (G x)) ≤ exp (-(100*y)))
    (hl : u + exp (-(88*y)) ≤ E s α (fun x ↦ E T β (F x))) :
    ∃ x z : Sample, G x z < 1 ∧ u ≤ F x z := by
  exact Cube.select hs ht (exp_pos _).le hf hg hh hD (by
    rw [← exp_add,show 12*y+-(100*y) = -(88*y) by ring];exact hl)

end
end
end ConductorCutoffs.Signs
