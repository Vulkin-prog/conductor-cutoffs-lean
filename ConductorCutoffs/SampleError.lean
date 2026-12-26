module

public import ConductorCutoffs.SignSample

/-! # Summing over the prime first indices, including the nonunits -/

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

namespace Frame

variable (h : Frame P θ κ c b)

include h

theorem raw_nonunit [NeZero q] (H : Uniform y ε)
    (hu : (q:ℝ) ≤ exp (5*y)) (ha : q.Coprime b.a.natAbs) (hm : ¬m.Coprime q)
    (hl : l ∈ b.L) :
    ‖(q:ℂ)*sampled b q l m‖ ≤ 6*b.M*remainderSize θ ε y := by
  have hp := NeZero.pos q
  have hq : (0:ℝ) < q := by exact_mod_cast hp
  have hv := h.mean_response H.pos H.hlog hl m
  rw [av,div_le_iff₀ h.np] at hv
  conv_rhs at hv => rw [h.N_eq]
  have hn := h.divisor H hp hu
  rw [sampled,responseSum,norm_mul,Complex.norm_natCast]
  calc
    _ ≤ q * ∑ n ∈ box b.N, |b.response l m n| * (exp (ε*y) * exp y/q) := by
      refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun n _ ↦ ?_) hq.le
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((nonunit_kernel ha hm n (exp_pos y).le).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn (exp_pos _).le) hq.le))
        (abs_nonneg _)
    _ = (∑ n ∈ box b.N, |b.response l m n|) * (exp (ε*y)*exp y) := by
      rw [← sum_mul]
      field_simp
    _ ≤ 6*exp ((ε-(1-θ)/2)*y)*exp (2*y)*(exp (ε*y)*exp y) :=
      mul_le_mul_of_nonneg_right hv (by positivity)
    _ = 6*exp y * exp (((3+θ)/2+2*ε)*y) := by
      rw [show ((3+θ)/2+2*ε)*y = ((ε-(1-θ)/2)*y+2*y)+ε*y by ring]
      simp only [exp_add]
      ring
    _ ≤ _ := by
      unfold remainderSize
      have := H.pos
      exact mul_le_mul (mul_le_mul_of_nonneg_left h.middle (by norm_num))
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) h.yp.le))
        (exp_pos _).le (mul_nonneg (by norm_num) h.mp.le)

theorem combined [NeZero q] (H : Uniform y ε)
    (hu : (q:ℝ) ≤ exp (5*y)) (ha : q.Coprime b.a.natAbs) (hl : l ∈ b.L) :
    ‖(q:ℂ)*(∑ m ∈ b.T, sampled b q l m) -
      ((Mq b q * (b.N * pickup b q l):ℝ):ℂ)‖ ≤ b.M * exp (((3+θ)/2+4*ε)*y) := by
  let Z := remainderSize θ ε y
  have hz : 0 < Z := remainder_pos ..
  have hp := h.mp
  have hw : (∑ m ∈ b.T, sampled b q l m) =
      (∑ m ∈ survivors b q, sampled b q l m) + ∑ m ∈ lost b q, sampled b q l m :=
    (sum_filter_add_sum_filter_not b.T (fun m ↦ m.Coprime q) (sampled b q l)).symm
  have h₁ : ‖(q:ℂ)*(∑ m ∈ survivors b q, sampled b q l m) -
      ((Mq b q * (b.N * pickup b q l):ℝ):ℂ)‖ ≤ 2*b.M*(4*Z) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.Mq_top q) (by positivity : 0 ≤ 4*Z))
    have h₃ : ((Mq b q * (b.N * pickup b q l):ℝ):ℂ) =
        ∑ _ ∈ survivors b q, ((b.N * pickup b q l:ℝ):ℂ) := by simp [Mq]
    rw [h₃,mul_sum,← sum_sub_distrib]
    conv_rhs => rw [Mq,← nsmul_eq_mul,← sum_const]
    exact norm_sum_le_of_le _ fun m hm ↦ h.raw_unit H hu ha (mem_filter.mp hm).2 hl
  have h₂ : ‖(q:ℂ)*(∑ m ∈ lost b q, sampled b q l m)‖ ≤ 5 * (6*b.M*Z) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.lost_card (NeZero.pos q) hu)
      (by positivity : 0 ≤ 6*b.M*Z))
    rw [mul_sum,← nsmul_eq_mul,← sum_const]
    exact norm_sum_le_of_le _ fun m hm ↦ h.raw_nonunit H hu ha (mem_filter.mp hm).2 hl
  rw [hw,mul_add,add_sub_right_comm]
  refine (norm_add_le ..).trans ((add_le_add h₁ h₂).trans ?_)
  rw [show ((3+θ)/2+4*ε)*y = ((3+θ)/2+3*ε)*y+ε*y by ring,exp_add]
  change _ ≤ b.M*(Z*exp (ε*y))
  linarith [mul_le_mul_of_nonneg_left H.const (mul_pos hp hz).le]

end Frame

end
end
end ConductorCutoffs.Signs
