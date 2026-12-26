module

public import ConductorCutoffs.SignUniform

/-! # Mean loss from the discarded rows -/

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
open FreeNumerator.Conduct
variable {C : ℝ} {z : FreeNumerator.Conduct.Data} {U : Region}

theorem Dual.split (w : Dual T Q wgt) (f : Frame P θ κ c b) (ω τ : Sample) :
    payoff b T Q wgt b.row ω τ ≤
    payoff b T Q wgt b.kept ω τ + payoff b T Q wgt (rest b) ω τ := by
  unfold payoff score
  rw [← eval_add]
  refine w.mono fun q _ ↦ ?_
  have he : test b q b.row ω τ - test b q b.kept ω τ = test b q (rest b) ω τ := by
    simp only [test,pairing,← sum_sub_distrib,← sub_mul,← Complex.ofReal_sub,draw_sub]
  simp only [signal,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (f.stretch_pos w.pos).le
  change ‖test b q b.row ω τ‖ ≤ ‖test b q b.kept ω τ‖ + ‖test b q (rest b) ω τ‖
  rw [← he,add_comm]
  exact norm_le_norm_sub_add ..

theorem Dual.removal (w : Dual T Q wgt) (f : Frame P θ κ c b)
    (R : Range b T Q) (H : Accurate b Q θ ε) :
    eval T Q wgt (fun q ↦ √(amplitude b Q q)) ≤
      2 * both b.T b.L (payoff b T Q wgt b.kept) +
      2 * both b.T b.L (payoff b T Q wgt (rest b)) + 3*exp ((θ-1+2*ε)*y/2) := by
  have ha := w.mono (fun q hq ↦ H.conditional f w.pos (R.subset hq) (R.cop q hq))
  rw [eval_add,eval_mul,eval_both _ _ _ _ _ (fun q ω τ ↦
    stretch b Q * ‖test b q b.row ω τ‖)] at ha
  change _ ≤ √3 * both b.T b.L (payoff b T Q wgt b.row) + _ at ha
  refine ha.trans (add_le_add ?_ (w.const (exp_pos _).le))
  rw [← mul_add,← both_add]
  exact mul_le_mul (by norm_num [Real.sqrt_le_iff])
    (Cube.mono fun ω _ τ _ ↦ w.split f ω τ)
    (Cube.nonneg fun _ _ _ _ ↦ w.score_nn f ..) (by norm_num)

theorem Dual.loss (w : Dual T Q wgt) (f : Frame P θ κ c b)
    (H : Bounded b T Q C) (hm : IntegralLength b.M) (hf : Fourier b A c ζ)
    (he : 12*exp ((3+C)*S y) ≤ exp (c/4*y)) :
    both b.T b.L (payoff b T Q wgt (rest b)) ≤ exp (-(c/8)*y) := by
  refine le_of_sq_le_sq ((w.averaged H f.np hm _).trans ?_) (exp_pos _).le
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hf.cost (costRate_pos C y).le) (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  rw [costRate,← mul_assoc,← mul_assoc]
  norm_num
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq ?_
  rw [sq,← exp_add,← exp_add]
  ring_nf

end
end
end ConductorCutoffs.Signs
