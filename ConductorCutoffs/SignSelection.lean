module

public import ConductorCutoffs.SignRoundChoice

/-! # Scale and round the retained rows while preserving a linear test -/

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

def payoff (b : System y) (T : Finset ℕ) (Q : ℝ) (wgt : ℕ → ℝ)
    (R : ℕ → ℕ → ℕ → ℝ) (ω τ : Sample) :=
  score b T Q wgt (left b.T ω) (draw b R ω τ)

def divide (β : ℕ → ℝ) (K : ℝ) (n : ℕ) := β n / K

theorem signal_div (b : System y) (Q : ℝ) (α β : ℕ → ℝ) (hK : 0 ≤ K) (q : ℕ) :
    signal b Q α (divide β K) q = signal b Q α β q / K := by
  have he : pairing b q α (divide β K) = pairing b q α β / (K:ℂ) := by
    simp only [pairing,divide,Complex.ofReal_div,div_mul_eq_mul_div,Finset.sum_div]
  rw [signal,signal,he,norm_div,Complex.norm_real,Real.norm_of_nonneg hK,← mul_div_assoc]

theorem score_div (b : System y) (T : Finset ℕ) (Q : ℝ) (wgt α β : ℕ → ℝ) (hK : 0 ≤ K) :
    score b T Q wgt α (divide β K) = score b T Q wgt α β / K := by
  simp only [score,eval,signal_div _ _ _ _ hK,← mul_div_assoc,← Finset.sum_div]
  rw [div_right_comm]

theorem Quiet.divide (h : Quiet X β u) (hK : 1 ≤ K) : Quiet X (divide β K) u := by
  intro ξ
  have he : ft X (Signs.divide β K) ξ = ft X β ξ / (K:ℂ) := by
    simp only [ft,Signs.divide,Complex.ofReal_div,div_mul_eq_mul_div,← Finset.sum_div]
    rw [div_right_comm]
  rw [he,norm_div,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hK)]
  exact (div_le_self (norm_nonneg _) hK).trans (h ξ)

theorem Dual.pick (w : Dual T Q wgt) (h : Frame P θ κ c b) (R : Range b T Q)
    (H : Threshold y A ζ) (hf : Fourier b A c ζ)
    (hs : b.T ⊆ s) (ht : s ⊆ box b.M) (hu : 0 < u)
    (hp : (u + exp (-(88*y)))*cap A y + exp (-(88*y)) ≤
      both b.T b.L (payoff b T Q wgt b.kept)) :
    ∃ x z : Sample, Quiet b.M (left s x) (4*exp (-ζ*y)) ∧
      Quiet b.N (left (box b.N) z) (4*exp (-ζ*y)) ∧
      u ≤ score b T Q wgt (left s x) (left (box b.N) z) := by
  have he (ω τ : Sample) : payoff b T Q wgt b.kept ω τ ≤ exp (12*y) :=
    w.score_bound h R (fun _ _ ↦ left_ok ..) (fun _ hn ↦ H.draw_top h hf ω τ hn)
  have hc := cap_pos H.positive h.yp
  obtain ⟨ω,τ,hc',hz⟩ := choose (legal_zero b.T) (legal_zero b.L) he (checkTest_nn b A ζ)
    (mul_pos (add_pos hu (exp_pos (-(88*y)))) hc) (H.check hf h) hp
  obtain ⟨hd,h₁,h₂⟩ := H.test_ok h hc'
  have ha : Supported b.M s (left b.T ω) := by
    refine ⟨ht,fun _ _ ↦ left_ok ..,fun m _ hm ↦ ?_⟩
    exact ite_eq_right (mt (@hs m) hm)
  have hb : Supported b.N (box b.N) (divide (draw b b.kept ω τ) (cap A y)) := by
    refine ⟨Subset.rfl,fun n hn ↦ ?_,fun n hn hh ↦ (hh hn).elim⟩
    rw [divide,abs_div,abs_of_pos hc,div_le_one hc]
    exact hd n hn
  refine w.rounding h R H ha hb h₁ (h₂.divide H.large) hu ?_
  rw [score_div _ _ _ _ _ _ hc.le,le_div_iff₀ hc]
  exact hz

end
end
end ConductorCutoffs.Signs
