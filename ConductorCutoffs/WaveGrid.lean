module

public import ConductorCutoffs.RandomRows
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # A real frequency grid for the two normalized Fourier sums -/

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

theorem wave_fract (ξ : ℝ) (n : ℕ) : wave (Int.fract ξ) n = wave ξ n := by
  have he : FreeNumerator.phase ((n:ℝ)*(⌊ξ⌋:ℝ)) = 1 :=
    FreeNumerator.phase_eq_one.mpr ⟨(n:ℤ)*⌊ξ⌋,by push_cast; rfl⟩
  rw [wave,wave,show (n:ℝ)*ξ = n*⌊ξ⌋+n*Int.fract ξ by
    rw [← mul_add,Int.floor_add_fract],FreeNumerator.phase_add,he,one_mul]

theorem wave_dist (ξ δ : ℝ) (n : ℕ) :
    ‖wave ξ n - wave δ n‖ ≤ n * |ξ-δ| * (2*Real.pi) := by
  have he : wave ξ n - wave δ n = (wave (ξ-δ) n - 1)*wave δ n := by
    rw [sub_mul,one_mul,wave,wave,wave,← FreeNumerator.phase_add,← mul_add,sub_add_cancel]
  rw [he,norm_mul,wave_norm,mul_one,wave,FreeNumerator.phase_ofReal,mul_comm _ Complex.I]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (by
    rw [Real.norm_eq_abs,abs_mul,abs_mul,Nat.abs_cast,abs_of_pos (by positivity : 0 < 2*Real.pi)])

theorem ft_fract (X : ℝ) (α : ℕ → ℝ) (ξ : ℝ) : ft X α (Int.fract ξ) = ft X α ξ := by
  simp only [ft,wave_fract]

theorem ft_dist (hx : 0 < X) (ha : 0 ≤ A) (hα : ∀ n ∈ box X, |α n| ≤ A)
    (ξ δ : ℝ) : ‖ft X α ξ - ft X α δ‖ ≤ 8*Real.pi*A*X*|ξ-δ| := by
  rw [ft,ft,← sub_div,← sum_sub_distrib,norm_div,Complex.norm_real,Real.norm_of_nonneg hx.le]
  let w := A*(2*X*|ξ-δ| *(2*Real.pi))
  calc
    _ ≤ av X (fun _ ↦ w) := by
      refine div_le_div_of_nonneg_right (norm_sum_le_of_le _ fun n hn ↦ ?_) hx.le
      rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      refine mul_le_mul (hα n hn) ((wave_dist ξ δ n).trans ?_) (norm_nonneg _) ha
      have hh := le_box hx.le hn
      gcongr
    _ ≤ 2*w := av_const hx w (by unfold w; positivity)
    _ = _ := by unfold w;ring

def mesh (y : ℝ) := exp (20*y)
def grid (y : ℝ) := Finset.range (⌊mesh y⌋₊+1)
def freq (y : ℝ) (k : ℕ) := (k:ℝ)/mesh y

theorem grid_card (hy : 0 ≤ y) : ((grid y).card:ℝ) ≤ 2*exp (20*y) := by
  rw [grid,card_range,Nat.cast_add,Nat.cast_one,mesh]
  linarith [Nat.floor_le (exp_pos (20*y)).le,one_le_exp_iff.mpr (by positivity : 0 ≤ 20*y)]

theorem grid_point (y ξ : ℝ) : ∃ k ∈ grid y, |Int.fract ξ - freq y k| ≤ 1 / mesh y := by
  have hu : 0 < mesh y := exp_pos _
  have hx := Int.fract_nonneg ξ
  let k := ⌊Int.fract ξ * mesh y⌋₊
  have hk : k ≤ ⌊mesh y⌋₊ := Nat.floor_mono (mul_le_of_le_one_left hu.le
    (Int.fract_lt_one ξ).le)
  refine ⟨k,mem_range.mpr (Nat.lt_succ_of_le hk),?_⟩
  have hl : (k:ℝ) ≤ Int.fract ξ * mesh y := Nat.floor_le (by positivity)
  have he : Int.fract ξ * mesh y < (k:ℝ)+1 := Nat.lt_floor_add_one _
  rw [freq,abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hu).mpr hl)),
    sub_le_iff_le_add,← add_div,le_div_iff₀ hu]
  linarith

def Quiet (X : ℝ) (α : ℕ → ℝ) (U : ℝ) := ∀ ξ : ℝ, ‖ft X α ξ‖ ≤ U

theorem quiet_of_grid (hx : 0 < X) (hu : X ≤ exp (2*y))
    (hα : ∀ n ∈ box X, |α n| ≤ exp y)
    (hz : 8*Real.pi ≤ exp ((17-ζ)*y))
    (hg : ∀ k ∈ grid y, ‖ft X α (freq y k)‖ ≤ exp (-ζ*y)) :
    Quiet X α (2*exp (-ζ*y)) := by
  intro ξ
  obtain ⟨k,hk,hd⟩ := grid_point y ξ
  have he := ft_dist hx (exp_pos _).le hα (Int.fract ξ) (freq y k)
  rw [← ft_fract]
  refine (norm_le_norm_sub_add _ (ft X α (freq y k))).trans ?_
  rw [two_mul]
  refine add_le_add (he.trans ?_) (hg k hk)
  calc
    _ ≤ exp ((17-ζ)*y)*exp y*exp (2*y)*(1/mesh y) := by gcongr
    _ = exp (-ζ*y) := by
      rw [mesh,mul_one_div,← exp_add,← exp_add,← exp_sub]
      ring_nf

end
end
end ConductorCutoffs.Signs
