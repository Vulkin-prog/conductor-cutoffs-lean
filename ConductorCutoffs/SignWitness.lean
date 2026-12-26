module

public import ConductorCutoffs.SignNorm

/-! # Admissible signs and witnesses for arbitrary lengths -/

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
variable {t R₀ R₁ : ℝ}
open Profiles hiding pairing gap score
open Cells
variable {O : Set (Profile ι)} {ν : Profile ι} {J₀ : ℕ → Prop}

/-- Supports for the first sequence. This includes both versions of (smallFT). -/
def Allowed (M : ℝ) (s : Finset ℕ) := firstSet M ⊆ s ∧ s ⊆ box M

theorem full_allowed (M : ℝ) : Allowed M (box M) := ⟨filter_subset ..,Subset.rfl⟩
theorem prime_allowed (M : ℝ) : Allowed M (firstSet M) := ⟨Subset.rfl,filter_subset ..⟩

def limit (y : ℝ) := exp (-y / √(log y))

def Common (a : ℤ) (M y : ℝ) (s : Finset ℕ) (z : Data) (u : Region) :=
  ∃ x w : Sample, z = datum a (left s x) (left (box ((exp y)^2)) w) ∧
    u = Examples.full M ((exp y)^2) ∧
    Quiet M (left s x) (limit y) ∧ Quiet ((exp y)^2) (left (box ((exp y)^2)) w) (limit y)

def extended (M y Q : ℝ) (z : Data) (u : Region) (q : ℕ) :=
  √M * sizeAt Q (M*(exp y)^2) (discrepancy z u (exp y) (exp y)) q

def Witness (a : ℤ) (M y Q p : ℝ) (s T : Finset ℕ) (v : ℝ) :=
  ∃ (z : Data) (u : Region), z.Ok M ((exp y)^2) Q ∧ u.Ok M ((exp y)^2) Q ∧
    Common a M y s z u ∧ v ≤ Transition.moment T Q p (extended M y Q z u)

theorem limit_ge (hz : 0 < ζ) : ∀ᶠ y : ℝ in atTop, exp (-ζ*y) ≤ limit y := by
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually
    (eventually_ge_atTop (ζ⁻¹^2))] with y hy hh
  have hh' : ζ⁻¹ ≤ √(log y) :=
    (sqrt_sq (by positivity : 0 ≤ ζ⁻¹)).symm.le.trans (sqrt_le_sqrt hh)
  have he := (inv_le_iff_one_le_mul₀ hz).mp hh'
  rw [limit,exp_le_exp,le_div_iff₀ (sqrt_pos_of_pos (log_pos hy))]
  nlinarith [mul_le_mul_of_nonneg_left he (zero_lt_one.trans hy).le]

theorem family_range (b : System y) (P : Classes ι) (J : ℕ → Prop) (O : Set (Profile ι))
    (hQ : 1 ≤ Q) (hu : Q ≤ b.M*b.N) : Range b (family P b.a y Q J O) Q :=
  ⟨hQ,hu,fun _ h ↦ (Transition.mem_selected.mp h).1.1,
    fun _ h ↦ (Transition.mem_selected.mp h).2.1.2⟩

theorem create (f : Frame P θ κ c b) (R : Range b T Q)
    (hM : IntegralLength b.M) (hV : IntegralLength (exp y))
    (hl : exp (-ζ*y) ≤ limit y)
    (hα : Quiet b.M (left s ω) (exp (-ζ*y)))
    (hβ : Quiet b.N (left (box b.N) τ) (exp (-ζ*y)))
    (h : v ≤ lp T Q p₀ (signal b Q (left s ω) (left (box b.N) τ)) ^2) :
    Witness b.a b.M y Q p₀ s T v := by
  let α := left s ω
  let β := left (box b.N) τ
  let z := datum b.a α β
  let u := Examples.full b.M b.N
  refine ⟨z,u,datum_ok b.a Q (normalized hM (fun _ _ ↦ left_ok ..))
    (normalized hV.square (fun _ _ ↦ left_ok ..)),Examples.full_ok ..,
    ⟨ω,τ,rfl,rfl,fun x ↦ (hα x).trans hl,fun x ↦ (hβ x).trans hl⟩,h.trans_eq ?_⟩
  rw [lp_sq R.pos (fun _ _ ↦ f.signal_nn R.pos _ _ _)]
  unfold Transition.moment
  congr 2
  exact sum_congr rfl fun q hq ↦ by
    let : NeZero q := ⟨(pos_box (R.subset hq)).ne'⟩
    change (signal b Q α β q)^p₀ = _
    exact congrArg (· ^ p₀) (signal_eq f.mp.le (R.cop q hq) α β Q)

structure Window (C δ y M Q : ℝ) : Prop where
  integral : IntegralLength (exp y)
  whole : IntegralLength M
  lower : exp y ≤ M
  upper : M ≤ exp y * exp (C*S y)
  low : exp ((1+δ)*y) ≤ Q
  high : Q ≤ M*(exp y)^2

theorem Window.one (w : Window C δ y M Q) (hd : 0 ≤ δ) (hy : 0 ≤ y) : 1 ≤ Q :=
  (one_le_exp_iff.mpr (by positivity)).trans w.low

theorem width (C : ℝ) : ∀ᶠ y : ℝ in atTop, ∀ {M Q δ : ℝ}, Window C δ y M Q →
    M ≤ exp (2*y) ∧ 2*Q ≤ exp (4*y) := by
  filter_upwards [scalar_small 2 C one_pos] with y he M Q δ w
  rw [one_mul] at he
  have ha : 2*M ≤ exp (2*y) := by
    rw [two_mul y, exp_add]
    refine (mul_le_mul_of_nonneg_left w.upper (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left he (exp_pos _).le
  refine ⟨by linarith [exp_pos y,w.lower],?_⟩
  refine (mul_le_mul_of_nonneg_left w.high (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans_eq (by
    rw [sq,← exp_add,← exp_add]; ring_nf)

end
end
end ConductorCutoffs.Signs
