module

public import ConductorCutoffs.SignTestPass

/-! # Biased sign rounding on any prescribed support -/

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

structure Supported (X : ℝ) (s : Finset ℕ) (α : ℕ → ℝ) : Prop where
  subset : s ⊆ box X
  bounded : ∀ i ∈ box X, |α i| ≤ 1
  off : ∀ i ∈ box X, i ∉ s → α i = 0

def noise (s : Finset ℕ) (α : ℕ → ℝ) (ω : Sample) (n : ℕ) := left s ω n - α n

def checkRound (y ζ X : ℝ) (s : Finset ℕ) (α : ℕ → ℝ) (ω : Sample) :=
  checkGrid y ζ X (noise s α ω)

theorem Supported.legal (h : Supported X s α) : Legal s α :=
  fun i hi ↦ h.bounded i (h.subset hi)

theorem Supported.expect (h : Supported X s α) (hi : n ∈ box X) :
    E s α (fun ω ↦ left s ω n) = α n := by
  by_cases hn : n ∈ s
  · simp only [left,ite_eq_left hn,expect_bit hn]
  simp only [left,ite_eq_right hn,E_const,h.off _ hi hn]

theorem Supported.diff (h : Supported X s α) (ω : Sample) (ξ : ℝ) :
    ft X (noise s α ω) ξ = Cube.diff s α (fun n ↦ wave ξ n/(X:ℂ)) ω := by
  rw [ft,Finset.sum_div]
  refine Eq.trans (sum_subset h.subset (f := fun n ↦
    (noise s α ω n:ℂ)*wave ξ n/(X:ℂ)) (fun n hn hh ↦ ?_)).symm ?_
  · simp [noise,left,hh,h.off n hn hh]
  exact sum_congr rfl fun n hn ↦ by
    rw [noise,left,ite_eq_left hn];ring

theorem Supported.variance (h : Supported X s α) (hx : 0 < X) (ξ : ℝ) :
    ∑ i ∈ s, ‖wave ξ i/(X:ℂ)‖^2 ≤ 2/X := by
  have hh := (Nat.cast_le.mpr (card_le_card h.subset)).trans (card_box hx.le)
  simp only [norm_div,wave_norm,Complex.norm_real,Real.norm_of_nonneg hx.le,sum_const,
    nsmul_eq_mul,div_pow,one_pow,mul_one_div]
  rw [div_le_div_iff₀ (sq_pos_of_pos hx) hx]
  nlinarith [mul_le_mul_of_nonneg_right hh hx.le]

theorem Threshold.noise (h : Threshold y A ζ) (hx : exp y ≤ X) (hs : Supported X s α)
    (ξ : ℝ) :
    E s α (fun ω ↦ penalty y (exp (-ζ*y)) ‖ft X (noise s α ω) ξ‖) ≤ exp (-(200*y)) := by
  simp only [penalty,hs.diff,E_div]
  exact attenuation (exp_pos _) (by positivity)
    (hs.legal.complex_moment _ (enough h.ypos).1) (h.linear_cost (by positivity)
      ((hs.variance ((exp_pos _).trans_le hx) ξ).trans (h.inverse hx)))

theorem Threshold.rounding (h : Threshold y A ζ) (hx : exp y ≤ X) (hs : Supported X s α) :
    E s α (checkRound y ζ X s α) ≤ 2*exp (20*y)*exp (-(200*y)) := by
  unfold checkRound checkGrid
  rw [E_sum]
  exact sum_cost (grid_card (zero_le_one.trans h.ypos)) _ (fun k _ ↦ h.noise hx hs (freq y k))

theorem Threshold.rounded (h : Threshold y A ζ) (hx : exp y ≤ X) (hx' : X ≤ exp (2*y))
    (hs : Supported X s α) (hq : Quiet X α (2*exp (-ζ*y)))
    (hg : checkRound y ζ X s α ω < 1) :
    Quiet X (left s ω) (4*exp (-ζ*y)) := by
  have he : ∀ n ∈ box X, |Signs.noise s α ω n| ≤ exp y := by
    intro n hn
    exact (abs_sub ..).trans ((add_le_add (left_ok ..) (hs.bounded n hn)).trans
      (by linarith [add_one_le_exp y,h.ypos]))
  have hu := h.grid_ok ((exp_pos _).trans_le hx) hx' he hg
  intro ξ
  have hh := hu ξ
  unfold Signs.noise at hh
  rw [ft_sub] at hh
  exact (norm_le_norm_sub_add _ (ft X α ξ)).trans (by linarith [hq ξ])

end
end
end ConductorCutoffs.Signs
