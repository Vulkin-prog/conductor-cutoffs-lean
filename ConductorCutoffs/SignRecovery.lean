module

public import ConductorCutoffs.SignRemoval

/-! # Recover a positive test after both rounds of sign selection -/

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

theorem Fourier.weaken (H : Fourier b A c ζ) (hy : 0 ≤ y) (hu : u ≤ ζ) :
    Fourier b A c u := by
  have he : exp (-(4*ζ)*y) ≤ exp (-(4*u)*y) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hy)
  exact ⟨H.row,H.cost,fun ξ ↦ (H.first ξ).trans he,fun ξ ↦ (H.second ξ).trans he⟩

theorem tiny_loss (K : ℝ) (hc : 0 < c) : ∀ᶠ y : ℝ in atTop,
    32*exp (-c*y) ≤ exp (-K*S y) := by
  filter_upwards [scalar_small 32 K hc] with y h
  rw [neg_mul,neg_mul,exp_neg,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),
    ← div_eq_inv_mul,le_div_iff₀ (exp_pos _)]
  exact h

theorem room_for_selection (H : Threshold y A ζ)
    (hu : 0 < u) (he : u ≤ 2*v + 2*w + 3*ρ)
    (hw : 32*w ≤ u) (hr : 32*ρ ≤ u) (hx : 32*exp (-(87:ℝ)*y) ≤ u) :
    (u/(4*cap A y) + exp (-(88*y)))*cap A y + exp (-(88*y)) ≤ v := by
  have hp := H.large
  have h₁ := mul_le_mul_of_nonneg_left H.top (exp_pos (-(88*y))).le
  rw [← exp_add,show -(88*y)+y=-(87:ℝ)*y by ring] at h₁
  have h₂ : exp (-(88*y)) ≤ exp (-(87:ℝ)*y) := exp_le_exp.mpr (by linarith [H.ypos])
  have ht : 0 < cap A y := by linarith
  rw [add_mul,← div_div,div_mul_cancel₀ _ ht.ne']
  linarith

theorem Dual.recover (w : Dual T Q wgt) (h : Frame P θ κ c b) (R : Range b T Q)
    (H : Threshold y A ζ) (hf : Fourier b A c ζ) (hb : Bounded b T Q C)
    (hm : IntegralLength b.M) (ha : Accurate b Q θ ((1-θ)/4))
    (hs : b.T ⊆ s) (ht : s ⊆ box b.M)
    (he : 12*exp ((3+C)*S y) ≤ exp (c/4*y))
    (hd : 32*exp (-(c/8)*y) ≤ u) (hr : 32*exp (-((1-θ)/4)*y) ≤ u)
    (hx : 32*exp (-(87:ℝ)*y) ≤ u)
    (hw : eval T Q wgt (fun q ↦ √(amplitude b Q q)) = u) :
    ∃ x z : Sample, Quiet b.M (left s x) (4*exp (-ζ*y)) ∧
      Quiet b.N (left (box b.N) z) (4*exp (-ζ*y)) ∧
      u/(4*cap A y) ≤ score b T Q wgt (left s x) (left (box b.N) z) := by
  have hu : 0 < u := lt_of_lt_of_le (by positivity) hx
  have hp := cap_pos H.positive h.yp
  have hh := w.removal h R ha
  rw [hw,show (θ-1+2*((1-θ)/4))*y/2 = -((1-θ)/4)*y by ring] at hh
  apply w.pick h R H hf hs ht (by positivity)
  exact room_for_selection H hu hh ((mul_le_mul_of_nonneg_left
    (w.loss h hb hm hf he) (by norm_num : (0:ℝ) ≤ 32)).trans hd) hr hx

end
end
end ConductorCutoffs.Signs
