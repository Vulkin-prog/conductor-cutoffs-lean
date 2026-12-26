module

public import ConductorCutoffs.SignRow

/-! # Absolute means for a given last prime and first index -/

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

theorem Good.interval (hd : Good a d) (hu : (d:ℝ) ≤ N) (hn : 0 < N) (m : ℕ) :
    av N (fun n ↦ |U a d (m*n)|) ≤ 3*(2^omega d/√(d:ℝ)) := by
  by_cases hm : m.Coprime d
  · have hh := ((U_cycle a d).scale m).av_abs hd.pos hn hu
    exact hh.trans (mul_le_mul_of_nonneg_left
      (((U_cycle a d).abs.avg_scale hd.pos hm).trans_le hd.absolute) (by norm_num))
  have he (n : ℕ) : ¬ (m*n).Coprime d := fun h ↦ hm (h.of_dvd_left (dvd_mul_right m n))
  simp [av,U,R,he]
  positivity

theorem Frame.card (h : Frame P θ κ c b) : (b.s.card:ℝ) ≤ exp (θ*y) := by
  have hh : b.s ⊆ upto (exp (θ*y)) :=
    fun d hd ↦ mem_Ioc.mpr ⟨(h.quadratic.good d hd).pos,(Nat.le_floor_iff
      (exp_pos _).le).mpr (h.size d hd)⟩
  exact (Nat.cast_le.mpr (card_le_card hh)).trans (by simpa [upto] using Nat.floor_le (exp_pos (θ*y)).le)

theorem Frame.gamma (h : Frame P θ κ c b) :
    ∑ d ∈ b.s, b.γ d ≤ exp (θ/2*y) := by
  have hh := sum_mul_sq_le_sq_mul_sq b.s (fun _ ↦ (1:ℝ)) b.γ
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  have hu := hh.trans ((mul_le_of_le_one_right (Nat.cast_nonneg _) h.norm).trans h.card)
  refine (le_sqrt_of_sq_le hu).trans_eq ?_
  rw [sqrt_eq_iff_eq_sq (exp_pos _).le (exp_pos _).le,sq,← exp_add]
  ring_nf

theorem Frame.mean_one (h : Frame P θ κ c b) (hε : 0 < ε) (hh : Real.log 2/ε ≤ log y)
    (hl : l ∈ b.L) (hd : d ∈ b.s) (m : ℕ) :
    av b.N (fun n ↦ |U b.a (l*d) (m*n)|) ≤ 6*exp ((ε-1/2)*y) := by
  have hg := h.good_mul hl hd
  have hw := h.range hl hd
  have hu : ((l*d:ℕ):ℝ) ≤ b.N := hw.2.trans (le_self_pow₀ (one_le_exp_iff.mpr h.yp.le)
      (by decide : (2:ℕ) ≠ 0))
  have he := (h.mul_rough hl hd).pow_le h.hy hg.pos hw.2 hε hh
  have hx : exp (y/2)/2 ≤ √((l*d:ℕ):ℝ) := by
    refine le_sqrt_of_sq_le ?_
    rw [div_pow,sq,← exp_add,add_halves]
    linarith [exp_pos y]
  refine (hg.interval hu h.np m).trans ?_
  have hp := (half_pos (exp_pos (y/2))).trans_le hx
  rw [show (ε-1/2)*y = ε*y-y/2 by ring,exp_sub]
  have hv := (div_le_div_of_nonneg_right he hp.le).trans
    (div_le_div_of_nonneg_left (exp_pos _).le (half_pos (exp_pos _)) hx)
  refine (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_
  ring

theorem Frame.mean_response (h : Frame P θ κ c b) (hε : 0 < ε)
    (hh : Real.log 2/ε ≤ log y) (hl : l ∈ b.L) (m : ℕ) :
    av b.N (fun n ↦ |b.response l m n|) ≤ 6*exp ((ε-(1-θ)/2)*y) := by
  have he (n : ℕ) : b.response l m n =
      ∑ d ∈ b.s, b.γ d * U b.a (l*d) (m*n) := by
    rw [System.response,System.profile,W,Finset.mul_sum]
    exact sum_congr rfl fun d hd ↦ by rw [U_mul (h.sep d hd l hl).symm];ring
  have hu (n : ℕ) (_ : n ∈ box b.N) :
      |b.response l m n| ≤ ∑ d ∈ b.s, b.γ d * |U b.a (l*d) (m*n)| := by
    rw [he]
    exact (abs_sum_le_sum_abs ..).trans_eq (sum_congr rfl fun d hd ↦ by
      rw [abs_mul,abs_of_pos (h.coef d hd)])
  refine (av_mono h.np.le hu).trans ?_
  simp only [av_sum,av_mul]
  refine (sum_le_sum (fun d hd ↦ mul_le_mul_of_nonneg_left
    (h.mean_one hε hh hl hd m) (h.coef d hd).le)).trans ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right h.gamma
    (by positivity : 0 ≤ 6*exp ((ε-1/2)*y))).trans_eq (by
      rw [mul_left_comm,← exp_add]; ring_nf)

end
end
end ConductorCutoffs.Signs
