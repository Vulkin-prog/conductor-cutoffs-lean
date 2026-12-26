module

public import ConductorCutoffs.RoughBounds
public import ConductorCutoffs.SignCondition

/-! # The deterministic input of the two sign families -/

namespace ConductorCutoffs.Signs
open Real Finset Filter ArithmeticFunction PrimeVariance
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {d e f g h j k l m n p q r x z : ℕ} {a : ℤ} {Y M V Q D : ℝ}
open FreeNumerator Resonator Primes
variable {F G : ℕ → ℝ} {y B θ σ η K c A r' : ℝ} {s : Finset ℕ} {γ : ℕ → ℝ}
variable {ι : Type*} {P : Classes ι}
variable {L : Finset ℕ} {u v w δ ε ρ κ : ℝ} {a₀ : ℕ}

structure System (y : ℝ) where
  a : ℤ
  M : ℝ
  D : ℝ
  σ : ℝ
  s : Finset ℕ
  γ : ℕ → ℝ
  L : Finset ℕ

namespace System

variable (b : System y)

def N (_b : System y) := (exp y)^2
def X := exp y/b.D
def T := firstSet b.M
def count := (b.L.card:ℝ)
def C := √(b.M*b.count)
def profile := W b.a b.s b.γ
def error := debt b.a b.s b.γ b.M y b.σ
def response (l m n : ℕ) := U b.a l (m*n) * b.profile (m*n)
def truncated (l m n : ℕ) := if b.error n ≤ 1 then b.response l m n else 0
def row (l m n : ℕ) := b.response l m n / b.C
def kept (l m n : ℕ) := b.truncated l m n / b.C

end System

structure Frame (P : Classes ι) (θ κ c : ℝ) (b : System y) : Prop where
  theta : θ < 1
  ypos : 2 ≤ y
  logs : 4 ≤ Real.log y
  offset : b.a ≠ 0
  small : (b.a.natAbs:ℝ) ≤ y
  middle : exp y ≤ b.M
  top : b.M ≤ exp (2*y)
  dlow : 1 ≤ b.D
  dhigh : b.D ≤ exp (θ*y)
  band : ∀ d ∈ b.s, b.D ≤ d ∧ (d:ℝ) < 4*b.D/3
  size : ∀ d ∈ b.s, (d:ℝ) ≤ exp (θ*y)
  admissible : ∀ d ∈ b.s, P.admissible d
  rough : ∀ d ∈ b.s, Rough y d
  coef : ∀ d ∈ b.s, 0 < b.γ d
  norm : Gram.energy b.s b.γ ≤ 1
  supply : ∀ l ∈ b.L, l.Prime ∧ P.admissible l ∧ 3/5*b.X ≤ l ∧ (l:ℝ) ≤ 7/10*b.X
  many : κ * (b.X / y) ≤ b.count
  kpos : 0 < κ
  high : y < 3/5*b.X
  sep : ∀ d ∈ b.s, ∀ l ∈ b.L, d.Coprime l
  quadratic : Quadratic b.a b.s b.γ b.M ((exp y)^2) y b.σ c

def system (P : Classes ι) (a : ℤ) (M D y σ : ℝ) (s : Finset ℕ) (γ : ℕ → ℝ) :
    System y := ⟨a,M,D,σ,s,γ,last P (exp y) D⟩

theorem frame [Nonempty ι] (P : Classes ι) (ha : a ≠ 0)
    (hb : 1 < B) (hθ : θ < 1) (hσ : θ+σ < 1) (K : ℝ) :
    ∃ κ, 0 < κ ∧ ∀ᶠ y : ℝ in atTop, ∀ {s : Finset ℕ} {γ : ℕ → ℝ} {M η A r' c D : ℝ},
      Chosen P y B θ σ η A r' c K D s γ → exp y ≤ M → M ≤ exp (2*y) →
      Frame P θ κ c (system P a M D y σ s γ) := by
  obtain ⟨κ,hk,hl⟩ := last_card P hθ B
  refine ⟨κ,hk,?_⟩
  filter_upwards [eventually_ge_atTop 2,tendsto_log_atTop.eventually (eventually_ge_atTop 4),
    eventually_ge_atTop (a.natAbs:ℝ),hl,pointwise P ha hθ.le hσ K]
    with y hy hh hu hs ht s γ M η A r' c D H hm hm'
  have hd := H.slice.lower
  have hd' := zero_lt_one.trans_le hd
  obtain ⟨h₀,h₁⟩ := hs hd H.D_upper
  have he : y ≤ y^B := by simpa using rpow_le_rpow_of_exponent_le (show 1 ≤ y by linarith) hb.le
  refine ⟨hθ,hy,hh,ha,hu,hm,hm',hd,H.D_upper,H.slice.range,H.upper,H.admissible,
    fun d h p h' ↦ (H.factors d h p h').1,H.pos,H.norm,
    fun _ h ↦ (mem_last (exp_pos y) hd').mp h,h₁,hk,he.trans_lt h₀,?_,ht H hm le_rfl⟩
  intro d hd l hl
  have hL := (mem_last (P := P) (exp_pos y) hd').mp hl
  exact large_coprime hL.1 (h₀.trans_le hL.2.2.1) (fun p hp ↦ (H.factors d hd p hp).2)
    (H.positive hd)

end
end
end ConductorCutoffs.Signs
