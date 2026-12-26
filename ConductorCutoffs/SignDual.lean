module

public import ConductorCutoffs.SignAverage
public import ConductorCutoffs.SignRounding

/-! # Testing the discrepancy by a single nonnegative vector on the moduli -/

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

structure Dual (T : Finset ℕ) (Q : ℝ) (wgt : ℕ → ℝ) : Prop where
  pos : 0 < Q
  subset : T ⊆ box Q
  nn : ∀ q ∈ T, 0 ≤ wgt q
  budget : ∑ q ∈ T, (wgt q)^2 ≤ 3*Q

def eval (T : Finset ℕ) (Q : ℝ) (wgt Z : ℕ → ℝ) :=
  (∑ q ∈ T, wgt q * Z q) / Q

def signal (b : System y) (Q : ℝ) (α β : ℕ → ℝ) (q : ℕ) :=
  stretch b Q * ‖pairing b q α β‖

def score (b : System y) (T : Finset ℕ) (Q : ℝ) (wgt α β : ℕ → ℝ) :=
  eval T Q wgt (signal b Q α β)

theorem eval_add (T : Finset ℕ) (Q : ℝ) (wgt F G : ℕ → ℝ) :
    eval T Q wgt (fun q ↦ F q + G q) = eval T Q wgt F + eval T Q wgt G := by
  simp only [eval,mul_add,sum_add_distrib,add_div]

theorem eval_mul (T : Finset ℕ) (Q a : ℝ) (wgt F : ℕ → ℝ) :
    eval T Q wgt (fun q ↦ a * F q) = a * eval T Q wgt F := by
  simp only [eval,← mul_div_assoc,mul_sum]
  exact congrArg (· / Q) (sum_congr rfl fun _ _ ↦ mul_left_comm ..)

theorem eval_E (T s : Finset ℕ) (Q : ℝ) (wgt u : ℕ → ℝ) (F : ℕ → Sample → ℝ) :
    eval T Q wgt (fun q ↦ E s u (F q)) = E s u (fun x ↦ eval T Q wgt (fun q ↦ F q x)) := by
  simp only [eval,E_div,E_sum,E_mul]

theorem eval_both (T s t : Finset ℕ) (Q : ℝ) (wgt : ℕ → ℝ)
    (F : ℕ → Sample → Sample → ℝ) :
    eval T Q wgt (fun q ↦ both s t (F q)) =
      both s t (fun x z ↦ eval T Q wgt (fun q ↦ F q x z)) := by
  simp only [eval,both_div,E_pair,both_mul]

theorem Dual.mono (h : Dual T Q wgt) (hh : ∀ q ∈ T, F q ≤ G q) :
    eval T Q wgt F ≤ eval T Q wgt G :=
  div_le_div_of_nonneg_right (sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left
    (hh q hq) (h.nn q hq)) h.pos.le

theorem Dual.nn_eval (h : Dual T Q wgt) (hh : ∀ q ∈ T, 0 ≤ F q) : 0 ≤ eval T Q wgt F :=
  div_nonneg (sum_nonneg fun q hq ↦ mul_nonneg (h.nn q hq) (hh q hq)) h.pos.le

theorem Dual.sum (h : Dual T Q wgt) : ∑ q ∈ T, wgt q ≤ 3*Q := by
  have he := sum_le_sum (s := T) (fun q _ ↦ show 2*wgt q ≤ 1 + (wgt q)^2 by
    nlinarith [sq_nonneg (wgt q - 1)])
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at he
  linarith [h.pos,h.budget,(Nat.cast_le.mpr (card_le_card h.subset)).trans (card_box h.pos.le)]

theorem Dual.const (h : Dual T Q wgt) (hu : 0 ≤ u) : eval T Q wgt (fun _ ↦ u) ≤ 3*u := by
  rw [eval,← sum_mul,div_le_iff₀ h.pos,mul_right_comm (3:ℝ) u Q]
  exact mul_le_mul_of_nonneg_right h.sum hu

theorem Dual.cauchy (h : Dual T Q wgt) (F : ℕ → ℝ) :
    (eval T Q wgt F)^2 ≤ 3 * ((∑ q ∈ T, F q ^ 2)/Q) := by
  rw [eval,div_pow,← mul_div_assoc,div_le_div_iff₀ (sq_pos_of_pos h.pos) h.pos]
  refine (mul_le_mul_of_nonneg_right ((sum_mul_sq_le_sq_mul_sq T wgt F).trans
    (mul_le_mul_of_nonneg_right h.budget (sum_nonneg fun _ _ ↦ sq_nonneg _))) h.pos.le).trans_eq ?_
  ring

theorem Frame.signal_nn (f : Frame P θ κ c b) (hQ : 0 < Q) (α β : ℕ → ℝ) (q : ℕ) :
    0 ≤ signal b Q α β q :=
  mul_nonneg (f.stretch_pos hQ).le (norm_nonneg _)

theorem Dual.score_nn (h : Dual T Q wgt) (f : Frame P θ κ c b) (α β : ℕ → ℝ) :
    0 ≤ score b T Q wgt α β := h.nn_eval fun _ _ ↦ f.signal_nn h.pos α β _

end
end
end ConductorCutoffs.Signs
