module

public import ConductorCutoffs.SignBilinear

/-! # A fourth-moment estimate and a first-moment lower bound for linear forms -/

namespace ConductorCutoffs.Cube
open Real Finset Filter
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {s t x z : Finset ℕ} {u v : ℕ → ℝ} {i j r : ℕ}
variable {α β : Type*}

theorem fourth_step (w z : ℂ) :
    (1-(1+0:ℝ)/2)*‖w-z‖^4 + ((1+0:ℝ)/2)*‖w+z‖^4 ≤
      ‖w‖^4 + 6*‖z‖^2 * ‖w‖^2 + ‖z‖^4 := by
  simp only [show 4 = 2*2 from rfl,pow_mul,complex_sq,Complex.sub_re,
    Complex.sub_im,Complex.add_re,Complex.add_im]
  linarith only [sq_nonneg (w.re*z.im-w.im*z.re)]

theorem linear_off (hi : i ∉ s) (hx : x ⊆ s) (b : ℕ → ℂ) :
    linear (insert i s) b x = linear s b x - b i := by
  have hh : i ∉ x := fun h ↦ hi (hx h)
  rw [linear,linear,sum_insert hi,show bit x i = -1 from ite_eq_right hh]
  push_cast
  ring

theorem linear_on (hi : i ∉ s) (x : Sample) (b : ℕ → ℂ) :
    linear (insert i s) b (insert i x) = linear s b x + b i := by
  have he (j) (hj : j ∈ s) : bit (insert i x) j = bit x j := by
    have hh : j ≠ i := fun h ↦ hi (h ▸ hj)
    simp [bit,hh]
  rw [linear,sum_insert hi,show bit (insert i x) i = 1 from ite_eq_left (mem_insert_self ..),Complex.ofReal_one,
    mul_one,add_comm]
  exact congrArg (· + b i) (sum_congr rfl fun j hj ↦ by rw [he j hj])

theorem fourth (s : Finset ℕ) (b : ℕ → ℂ) :
    fair s (fun x ↦ ‖linear s b x‖^4) ≤ 3*(∑ i ∈ s, ‖b i‖^2)^2 := by
  induction s using Finset.induction_on with
  | empty => simp [linear,fair,E_const]
  | @insert i s hi ih =>
    rw [fair,E_insert hi,sum_insert hi]
    refine le_trans (b := fair s (fun x ↦ ‖linear s b x‖^4 + 6*‖b i‖^2 * ‖linear s b x‖^2 +
      ‖b i‖^4)) ((legal_zero s).mono fun x hx ↦ ?_) ?_
    · rw [linear_off hi hx,linear_on hi,smul_eq_mul,smul_eq_mul]
      exact fourth_step ..
    rw [fair,E_add,E_const,E_add,E_mul]
    have he := linear_sq s b
    unfold fair at ih he
    rw [he]
    linarith [sq_nonneg (‖b i‖^2)]

theorem fourth_scalar {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    3*z^2*x^2 ≤ x^4 + 2*z^3*x := by
  linarith only [mul_nonneg (mul_nonneg hx (sq_nonneg (x-z))) (add_nonneg hx
    (by positivity : 0 ≤ 2*z))]

theorem lower (s : Finset ℕ) (b : ℕ → ℂ) :
    √(∑ i ∈ s, ‖b i‖^2) ≤ √3 * fair s (fun x ↦ ‖linear s b x‖) := by
  let v := ∑ i ∈ s, ‖b i‖^2
  have hv : 0 ≤ v := sum_nonneg fun _ _ ↦ sq_nonneg _
  let z := √3 * √v
  have hz : 0 ≤ z := by unfold z; positivity
  have he : z^2 = 3*v := by unfold z;rw [mul_pow,sq_sqrt (by norm_num),sq_sqrt hv]
  have ht := (legal_zero s).mono fun x _ ↦ fourth_scalar (norm_nonneg (linear s b x)) hz
  simp only [E_mul,E_add] at ht
  have hs := linear_sq s b
  have hh := fourth s b
  unfold fair at hs hh
  rw [hs,show z^3 = z^2*z by ring,he] at ht
  rcases hv.eq_or_lt with h|h
  · have h₀ := (legal_zero s).nn (fun x _ ↦ norm_nonneg (linear s b x))
    change √v ≤ _
    rw [← h,sqrt_zero]
    exact mul_nonneg (sqrt_nonneg _) h₀
  have hu : v ≤ z * fair s (fun x ↦ ‖linear s b x‖) := by
    apply le_of_mul_le_mul_left _ h
    unfold fair v
    linarith
  apply le_of_mul_le_mul_left _ (sqrt_pos_of_pos h)
  rw [mul_self_sqrt hv,← mul_assoc,mul_comm (√v)]
  exact hu

end
end
end ConductorCutoffs.Cube
