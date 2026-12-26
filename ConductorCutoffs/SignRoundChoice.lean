module

public import ConductorCutoffs.SignPayoff

/-! # Preservation of every linear test under biased rounding -/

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

theorem expect_pairing (hs : Supported b.M s α) (ht : Supported b.N T β) (q : ℕ) :
    E s α (fun x ↦ E T β (fun z ↦ pairing b q (left s x) (left T z))) =
      pairing b q α β := by
  simp only [pairing,E_sum,E_mul_right,E_cast,E_mul]
  refine sum_congr rfl fun n hn ↦ ?_
  rw [ht.expect hn]
  exact congrArg (_ * ·) (sum_congr rfl fun m hm ↦ by rw [hs.expect hm])

theorem Dual.expected (w : Dual T Q wgt) (h : Frame P θ κ c b)
    (hs : Supported b.M s α) (ht : Supported b.N J β) :
    score b T Q wgt α β ≤
      E s α (fun x ↦ E J β (fun z ↦ score b T Q wgt (left s x) (left J z))) := by
  have hh (q : ℕ) (_ : q ∈ T) : signal b Q α β q ≤
      E s α (fun x ↦ E J β (fun z ↦ signal b Q (left s x) (left J z) q)) := by
    simp only [signal,E_mul]
    rw [← expect_pairing hs ht q]
    refine mul_le_mul_of_nonneg_left ?_ (h.stretch_pos w.pos).le
    exact (hs.legal.norm _).trans (hs.legal.mono fun _ _ ↦ ht.legal.norm _)
  have he := w.mono hh
  simp only [eval_E] at he
  exact he

theorem Threshold.both_round (h : Threshold y A ζ) (f : Frame P θ κ c b)
    (hs : Supported b.M s α) (ht : Supported b.N J β) :
    E s α (fun x ↦ E J β (fun z ↦ checkRound y ζ b.M s α x + checkRound y ζ b.N J β z)) ≤
      exp (-(100*y)) := by
  simp only [E_add,E_const]
  have he := add_le_add (h.rounding f.middle hs) (h.rounding f.N_large ht)
  linarith only [he,h.pay,show 0 ≤ 2*exp (2*y)*exp (-(200*y)) by positivity]

theorem Dual.rounding (w : Dual T Q wgt) (h : Frame P θ κ c b) (R : Range b T Q)
    (H : Threshold y A ζ) (hs : Supported b.M s α) (ht : Supported b.N (box b.N) β)
    (hq : Quiet b.M α (2*exp (-ζ*y))) (hq' : Quiet b.N β (2*exp (-ζ*y)))
    (hu : 0 < u) (hp : u + exp (-(88*y)) ≤ score b T Q wgt α β) :
    ∃ x z : Sample, Quiet b.M (left s x) (4*exp (-ζ*y)) ∧
      Quiet b.N (left (box b.N) z) (4*exp (-ζ*y)) ∧
      u ≤ score b T Q wgt (left s x) (left (box b.N) z) := by
  let F (x z : Sample) := score b T Q wgt (left s x) (left (box b.N) z)
  have hh : 1 ≤ exp (3*y) := one_le_exp_iff.mpr (by linarith [h.yp])
  have he (x z : Sample) : F x z ≤ exp (12*y) :=
    w.score_bound h R (fun _ _ ↦ left_ok ..) (fun _ _ ↦ (left_ok ..).trans hh)
  obtain ⟨x,z,hc,hz⟩ := choose hs.legal ht.legal he (G := fun x z ↦
    checkRound y ζ b.M s α x + checkRound y ζ b.N (box b.N) β z)
    (fun _ _ ↦ add_nonneg (checkGrid_nn ..) (checkGrid_nn ..))
    hu (H.both_round h hs ht) (hp.trans (w.expected h hs ht))
  refine ⟨x,z,H.rounded h.middle h.top hs hq ?_,H.rounded h.N_large h.N_eq.le ht hq' ?_,hz⟩
  · exact lt_of_le_of_lt (le_add_of_nonneg_right (checkGrid_nn ..)) hc
  exact lt_of_le_of_lt (le_add_of_nonneg_left (checkGrid_nn ..)) hc

end
end
end ConductorCutoffs.Signs
