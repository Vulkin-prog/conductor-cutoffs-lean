module

public import ConductorCutoffs.SignData

/-! # A uniform bound for the normalized square over arbitrary restricted moduli -/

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

def second (b : System y) (T : Finset ℕ) (Q : ℝ) (α β : ℕ → ℝ) :=
  (∑ q ∈ T, (signal b Q α β q)^2)/Q

def costRate (C y : ℝ) := 4*exp ((3+C)*S y)

theorem second_nn (h : Range b T Q) (α β : ℕ → ℝ) : 0 ≤ second b T Q α β :=
  div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) h.pos.le

theorem costRate_pos (C y : ℝ) : 0 < costRate C y := by unfold costRate;positivity

theorem second_le (hM : 0 ≤ b.M) (hN : 0 ≤ b.N) (R : Range b T Q) (α β : ℕ → ℝ) :
    second b T Q α β ≤ b.M *
      errorMean (b.M*b.N) Q (exp y) (exp y) 2 (datum b.a α β) (Examples.full b.M b.N)^2 := by
  let g := discrepancy (datum b.a α β) (Examples.full b.M b.N) (exp y) (exp y)
  have he (q : ℕ) (hq : q ∈ T) :
      signal b Q α β q ^2 = b.M * (sizeAt Q (b.M*b.N) g q)^2 := by
    let : NeZero q := ⟨(pos_box (R.subset hq)).ne'⟩
    rw [signal_eq hM (R.cop q hq),mul_pow,sq_sqrt hM]
  rw [second,sum_congr rfl he,← mul_sum,mul_div_assoc,errorMean,
    moment_sq _ _ _ _ _ R.pos.le (mul_nonneg hM hN),div_self (by norm_num : (2:ℝ)≠0),
    rpow_one]
  simp only [rpow_two]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg R.subset (fun _ _ _ ↦ sq_nonneg _)) R.pos.le) hM

theorem Frame.regime (h : Frame P θ κ c b) (hx : b.M ≤ exp y * exp (C*S y)) :
    b.M * (exp ((2+1)*S y) * (ConductorCutoffs.target (b.M*b.N) b.N (exp y) (exp y) +
      1/b.M)) ≤ costRate C y := by
  have he := h.mp
  have ht := exp_pos y
  have hu : b.M*(ConductorCutoffs.target (b.M*b.N) b.N (exp y) (exp y)+1/b.M) =
      2*(b.M/exp y)+2 := by
    rw [ConductorCutoffs.target,min_self,max_self,System.N]
    field_simp
    ring
  rw [mul_left_comm,hu,costRate,add_mul (3:ℝ) C,exp_add,mul_left_comm (4:ℝ)]
  norm_num
  have h₀ : 1 ≤ b.M/exp y := (one_le_div ht).mpr h.middle
  have h₁ : b.M/exp y ≤ exp (C*S y) := (div_le_iff₀ ht).mpr (by rwa [mul_comm _ (exp y)])
  exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le

structure Bounded (b : System y) (T : Finset ℕ) (Q C : ℝ) : Prop where
  range : Range b T Q
  estimate : ∀ α β : ℕ → ℝ, Normalized b.M α → Normalized b.N β →
    second b T Q α β ≤ costRate C y

theorem bounded (P : Classes ι) (θ κ c C : ℝ) :
    ∀ᶠ y : ℝ in atTop, ∀ {b : System y} {T : Finset ℕ} {Q : ℝ}, Frame P θ κ c b →
      Range b T Q → b.M ≤ exp y * exp (C*S y) → Bounded b T Q C := by
  filter_upwards [Tilted.uniform (by norm_num : (0:ℝ)<4) one_pos]
    with y H b T Q h R hx
  have hl : b.M*b.N ≤ (exp y)^(4:ℝ) := h.product.trans_eq (by rw [← exp_mul]; ring_nf)
  refine ⟨R,fun α β hα hβ ↦ (second_le h.mp.le h.np.le R α β).trans ?_⟩
  have he := H (h.params R) hl (max_self _).le (datum_ok b.a Q hα hβ) (Examples.full_ok ..)
  exact (mul_le_mul_of_nonneg_left he h.mp.le).trans (h.regime hx)

theorem Bounded.scale (H : Bounded b T Q C) (hN : 0 < b.N)
    (hα : Normalized b.M α) (β : ℕ → ℝ) :
    second b T Q α β ≤ costRate C y * av b.N (fun n ↦ β n ^2) := by
  let V := av b.N (fun n ↦ β n ^ 2)
  have hv : 0 ≤ V := av_nn hN.le fun _ _ ↦ sq_nonneg _
  rcases hv.eq_or_lt with hh|hh
  · have hz : ∑ n ∈ box b.N, β n ^ 2 = 0 := (div_eq_zero_iff.mp hh.symm).resolve_right hN.ne'
    have hβ (n : ℕ) (hn : n ∈ box b.N) := sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hz n hn)
    have he (q : ℕ) : pairing b q α β = 0 :=
      sum_eq_zero fun n hn ↦ by rw [hβ n hn,Complex.ofReal_zero,zero_mul]
    change _ ≤ costRate C y * V
    simp [second,signal,he,← hh]
  have hs := sqrt_pos_of_pos hh
  have he : Normalized b.N (divide β √V) := by
    simp only [Normalized,divide,div_pow,sq_sqrt hv,← Finset.sum_div]
    rw [div_le_iff₀ hh]
    unfold V av
    rw [mul_div_cancel₀ _ hN.ne']
  have hu := H.estimate α _ hα he
  have ht : second b T Q α (divide β √V) = second b T Q α β / V := by
    simp only [second,signal_div _ _ _ _ hs.le,div_pow,sq_sqrt hv,← Finset.sum_div]
    rw [div_right_comm]
  rw [ht,div_le_iff₀ hh] at hu
  exact hu

theorem Dual.averaged (w : Dual T Q wgt) (H : Bounded b T Q C) (hn : 0 < b.N)
    (hm : IntegralLength b.M) (R : ℕ → ℕ → ℕ → ℝ) :
    (both b.T b.L (payoff b T Q wgt R))^2 ≤
      3 * (costRate C y * av b.N (square b R)) := by
  have he (ω τ : Sample) :
      payoff b T Q wgt R ω τ ^2 ≤ 3 * (costRate C y *
        av b.N (fun n ↦ draw b R ω τ n ^2)) :=
    (w.cauchy (signal b Q (left b.T ω) (draw b R ω τ))).trans (mul_le_mul_of_nonneg_left
      (H.scale hn (normalized hm (fun _ _ ↦ left_ok ..)) _) (by norm_num))
  refine (both_square b.T b.L (payoff b T Q wgt R)).trans ((Cube.mono
    (fun ω _ τ _ ↦ he ω τ)).trans_eq ?_)
  rw [both_mul,both_mul,both_av]

end
end
end ConductorCutoffs.Signs
