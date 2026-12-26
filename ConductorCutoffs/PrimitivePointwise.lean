module

public import ConductorCutoffs.PrimitiveError

/-! # The deterministic exceptional term in Lemma 7.1 -/

namespace ConductorCutoffs.Signs
open Real Finset Filter ArithmeticFunction PrimeVariance
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {d e f g h j k l m n p q r x z : ℕ} {a : ℤ} {X Y M N V Q D : ℝ}
open FreeNumerator Resonator Primes
variable {F G : ℕ → ℝ} {y B θ σ η K c A r' : ℝ} {s : Finset ℕ} {γ : ℕ → ℝ}
variable {ι : Type*} {P : Classes ι}

structure Quadratic (a : ℤ) (s : Finset ℕ) (γ : ℕ → ℝ)
    (M N y σ c : ℝ) : Prop where
  good : ∀ d ∈ s, Good a d
  nonneg : ∀ n : ℕ, 0 ≤ debt a s γ M y σ n
  square : ∀ n : ℕ, av M (fun m ↦ W a s γ (m*n)^2) ≤ 2 + debt a s γ M y σ n
  loss : av N (debt a s γ M y σ) ≤ 6*exp (-c*y)

/-- Lemma 7.1 with the same power saving as in the selection theorem,
uniform for all longer intervals M and N. -/
theorem pointwise (P : Classes ι) (ha : a ≠ 0) (hθ : θ ≤ 1) (hσ : θ+σ < 1) (K : ℝ) :
    ∀ᶠ y : ℝ in atTop, ∀ {s : Finset ℕ} {γ : ℕ → ℝ} {M N B η A r' c D : ℝ},
      Chosen P y B θ σ η A r' c K D s γ → exp y ≤ M → (exp y)^2 ≤ N →
      Quadratic a s γ M N y σ c := by
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (a.natAbs:ℝ),
    cost_small hσ K] with y hy hu hc s γ M N B η A r' c D H hM hN
  have hp := (exp_pos y).trans_le hM
  have hn := (sq_pos_of_pos (exp_pos y)).trans_le hN
  have hγ : ∀ d ∈ s, 0 ≤ γ d := fun _ h ↦ (H.pos _ h).le
  have hg (d : ℕ) (hd : d ∈ s) :=
    Good.of_factors ha hy hu (H.sf d hd) (fun p hh ↦ (H.factors d hd p hh).1)
  have he (d : ℕ) (hd : d ∈ s) : (d:ℝ) ≤ exp y :=
    (H.upper d hd).trans (exp_le_exp.mpr (mul_le_of_le_one_left (by linarith) hθ))
  refine ⟨hg,debt_nn hγ hp.le a y σ,fun n ↦ ?_,
    (debt_bound hg he hp hn hN hγ y σ).trans
      (mul_le_mul_of_nonneg_left H.distant (by norm_num))⟩
  have hh := (mul_le_mul_of_nonneg_left H.absolute
    (by unfold cost; positivity : 0 ≤ cost M y θ σ)).trans (hc hM)
  exact (pointwise_bound hg H.upper hp hγ n σ).trans
    (add_le_add (by linarith [H.norm]) le_rfl)

end
end
end ConductorCutoffs.Signs
