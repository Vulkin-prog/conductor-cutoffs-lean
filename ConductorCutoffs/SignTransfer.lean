module

public import ConductorCutoffs.SignRecovery
public import ConductorCutoffs.SignDuality

/-! # The sign transfer with a loss of only three half powers of the logarithm -/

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

/-- Lemma 8.1. The support of the first sequence can be prescribed anywhere
between the primes and the full interval. The constants are uniform in the
order, the set of moduli and the support. -/
theorem transfer (P : Classes ι) (hθ : θ < 1) (hk : 0 < κ) (hc : 0 < c) (C K : ℝ) :
    ∃ D ζ : ℝ, 0 < D ∧ 0 < ζ ∧ ∀ᶠ y : ℝ in atTop,
    ∀ {b : System y} {T : Finset ℕ} {Q p : ℝ}, Frame P θ κ c b → IntegralLength b.M →
      Range b T Q → b.M ≤ exp y * exp (C*S y) → 1 ≤ p → p ≤ 2 →
      exp (-K*S y) ≤ lp T Q p (fun q ↦ √(amplitude b Q q)) →
      ∀ {s : Finset ℕ}, b.T ⊆ s → s ⊆ box b.M →
      ∃ x z : Sample, Quiet b.M (left s x) (exp (-ζ*y)) ∧
        Quiet b.N (left (box b.N) z) (exp (-ζ*y)) ∧
        lp T Q p (fun q ↦ √(amplitude b Q q)) ≤
          D*y*√y * lp T Q p (signal b Q (left s x) (left (box b.N) z)) := by
  obtain ⟨z,zh,_,hz⟩ := fourier P hθ hk hc
  let ζ := min z (1/8)
  have hp : 0 < ζ := lt_min zh (by norm_num)
  let A := 3 * spike θ κ
  have ha : 0 < A := mul_pos (by norm_num) (spike_pos hθ hk)
  refine ⟨4*gate A,ζ/2,mul_pos (by norm_num) (gate_pos ha),by positivity,?_⟩
  filter_upwards [hz,threshold ha hp (min_le_right ..),bounded P θ κ c C,
    uniform_at (show 0 < (1-θ)/4/4 by linarith),scalar_small 12 (3+C) (show 0 < c/4 by linarith),
    tiny_loss K (show 0 < c/8 by linarith),tiny_loss K (show 0 < (1-θ)/4 by linarith),
    tiny_loss K (show 0 < (87:ℝ) by norm_num),const_small 4 (show 0 < ζ/2 by linarith)]
    with y hF H hb hu he hd hr hx hv b T Q p f hm R hM h₁ h₂ hl s hs ht
  obtain ⟨wgt,w,hw,hle⟩ := dual_vector R.pos R.subset h₁ h₂
    (fun _ _ ↦ sqrt_nonneg _) ((exp_pos _).trans_le hl)
  obtain ⟨x,τ,hx',ht',h⟩ := w.recover f R H ((hF f).weaken f.yp.le (min_le_left ..))
    (hb f R hM) hm (f.accurate hu R.pos R.high) hs ht he
    (hd.trans hl) (hr.trans hl) (hx.trans hl) hw
  have hz' : 4*exp (-ζ*y) ≤ exp (-(ζ/2)*y) := by
    refine (mul_le_mul_of_nonneg_right hv (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    ring_nf
  refine ⟨x,τ,fun ξ ↦ (hx' ξ).trans hz',fun ξ ↦ (ht' ξ).trans hz',?_⟩
  have hp' := cap_pos ha f.yp
  have hy := h.trans (hle _ (fun _ _ ↦ f.signal_nn R.pos _ _ _))
  rw [div_le_iff₀ (by positivity),mul_comm _ (4*cap A y)] at hy
  exact hy.trans_eq (by rw [cap];ring)

end
end
end ConductorCutoffs.Signs
