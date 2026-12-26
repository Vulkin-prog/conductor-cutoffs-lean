module

public import ConductorCutoffs.FirstPrimes
public import ConductorCutoffs.PrimitiveSample
public import ConductorCutoffs.KernelNonunit
public import ConductorCutoffs.SignRowMean

/-! # Uniform main term for one prime in the first sequence -/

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

structure Uniform (y ε : ℝ) : Prop where
  pos : 0 < ε
  hlog : Real.log 2/ε ≤ log y
  tau : ∀ {n : ℕ}, 0 < n → (n:ℝ) ≤ exp (6*y) → (n.divisors.card:ℝ) ≤ exp (ε*y)
  const : 38 ≤ exp (ε*y)

theorem uniform_at (he : 0 < ε) : ∀ᶠ y : ℝ in atTop, Uniform y ε := by
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (Real.log 2/ε)),
    divisor_small he (by norm_num : (0:ℝ)<6),const_small 38 he] with y hh ht hu
  exact ⟨he,hh,ht,hu⟩

def pickup (b : System y) (q l : ℕ) :=
  ∑ d ∈ b.s, b.γ d * (hit q (exp y) (l*d) * √(phi (l*d)))

def sampled (b : System y) (q l m : ℕ) :=
  responseSum q b.a (exp y) b.N m (b.response l m)

def remainderSize (θ ε y : ℝ) := exp (((3+θ)/2+3*ε)*y)

theorem remainder_pos (θ ε y : ℝ) : 0 < remainderSize θ ε y := exp_pos _

namespace Frame

variable (h : Frame P θ κ c b)

include h

theorem divisor (H : Uniform y ε) (hq : 0 < q) (hu : (q:ℝ) ≤ exp (5*y)) :
    (q.divisors.card:ℝ) ≤ exp (ε*y) :=
  H.tau hq (hu.trans (exp_le_exp.mpr (by linarith [h.yp])))

theorem sample [NeZero q] (H : Uniform y ε)
    (hu : (q:ℝ) ≤ exp (5*y)) (ha : q.Coprime b.a.natAbs) (hm : m.Coprime q)
    (hl : l ∈ b.L) (hd : d ∈ b.s) :
    ‖(q:ℂ)*responseSum q b.a (exp y) b.N m (fun n ↦ U b.a (l*d) (m*n)) -
      ((b.N * hit q (exp y) (l*d) * √(phi (l*d)):ℝ):ℂ)‖ ≤ 4*exp ((3/2+3*ε)*y) := by
  have hh := h.good_mul hl hd
  have hq := NeZero.pos q
  have hv := (h.range hl hd).2
  have ht := H.tau (Nat.lcm_pos hq hh.pos) (h.lcm_upper hu hv hq hh.pos)
  refine (sample_unit hh.pos hv (h.phi_lower hl hd) ha hh.unit hm h.np.le).trans ?_
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (h.divisor H hq hu) 2)
    (mul_le_mul_of_nonneg_right ht (by positivity)) (by positivity) (sq_nonneg _)).trans_eq ?_
  rw [← exp_half,sq,← exp_add]
  have hw : (3/2+3*ε)*y = (ε*y+ε*y)+(ε*y+(y+y/2)) := by ring
  simp only [hw,exp_add]
  ring

theorem raw_expand (q : ℕ) (hl : l ∈ b.L) (m : ℕ) :
    sampled b q l m = ∑ d ∈ b.s, (b.γ d:ℂ) *
      responseSum q b.a (exp y) b.N m (fun n ↦ U b.a (l*d) (m*n)) := by
  have he (n : ℕ) : b.response l m n =
      ∑ d ∈ b.s, b.γ d * U b.a (l*d) (m*n) := by
    rw [System.response,System.profile,W,Finset.mul_sum]
    exact sum_congr rfl fun d hd ↦ by rw [U_mul (h.sep d hd l hl).symm];ring
  simp only [sampled,responseSum,he,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum,
    mul_assoc]
  rw [sum_comm]

theorem raw_unit [NeZero q] (H : Uniform y ε)
    (hu : (q:ℝ) ≤ exp (5*y)) (ha : q.Coprime b.a.natAbs) (hm : m.Coprime q)
    (hl : l ∈ b.L) :
    ‖(q:ℂ)*sampled b q l m - ((b.N * pickup b q l:ℝ):ℂ)‖ ≤ 4*remainderSize θ ε y := by
  rw [h.raw_expand q hl,pickup,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum,mul_sum,
    ← sum_sub_distrib]
  let X := 4*exp ((3/2+3*ε)*y)
  calc
    _ ≤ ∑ d ∈ b.s, b.γ d * X := by
      refine norm_sum_le_of_le _ fun d hd ↦ ?_
      rw [Complex.ofReal_mul,mul_left_comm (q:ℂ),mul_left_comm (b.N:ℂ),← mul_sub,
        norm_mul,Complex.norm_real,Real.norm_of_nonneg (h.coef d hd).le]
      refine mul_le_mul_of_nonneg_left ?_ (h.coef d hd).le
      simpa only [Complex.ofReal_mul,mul_assoc] using h.sample H hu ha hm hl hd
    _ ≤ exp (θ/2*y)*X := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right h.gamma (by unfold X; positivity)
    _ = _ := by
      rw [remainderSize,show ((3+θ)/2+3*ε)*y = θ/2*y+(3/2+3*ε)*y by ring,exp_add]
      unfold X
      ring

end Frame

end
end
end ConductorCutoffs.Signs
