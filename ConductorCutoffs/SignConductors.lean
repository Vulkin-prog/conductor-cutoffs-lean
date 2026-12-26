module

public import ConductorCutoffs.SignSystem

/-! # Recovery of the conductor scale and primitive density -/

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

theorem hy : 1 < y := lt_of_lt_of_le (by norm_num) h.ypos
theorem yp : 0 < y := zero_lt_one.trans h.hy
theorem mp : 0 < b.M := (exp_pos y).trans_le h.middle
theorem np : 0 < b.N := by
  have hy := h.yp
  exact sq_pos_of_pos (exp_pos y)
theorem dp : 0 < b.D := zero_lt_one.trans_le h.dlow
theorem xp : 0 < b.X := div_pos (exp_pos y) h.dp
theorem cp : 0 < b.count := (mul_pos h.kpos (div_pos h.xp h.yp)).trans_le h.many
theorem root : 0 < b.C := sqrt_pos_of_pos (mul_pos h.mp h.cp)
theorem C_sq : b.C^2 = b.M*b.count := sq_sqrt (mul_pos h.mp h.cp).le

theorem exp_le : exp ((1-θ)*y) ≤ b.X := by
  rw [sub_mul,one_mul,exp_sub]
  exact div_le_div_of_nonneg_left (exp_pos _).le h.dp h.dhigh

theorem Tcard : (b.T.card:ℝ) ≤ 2*b.M := first_card h.mp.le

theorem Lcard : b.count ≤ exp y := by
  have hh : b.L ⊆ upto (exp y) := by
    intro l hl
    have H := h.supply l hl
    refine mem_Ioc.mpr ⟨H.1.pos,(Nat.le_floor_iff (exp_pos _).le).mpr ?_⟩
    exact H.2.2.2.trans ((mul_le_of_le_one_left h.xp.le (by norm_num)).trans
      (div_le_self (exp_pos _).le h.dlow))
  exact (Nat.cast_le.mpr (card_le_card hh)).trans (by simpa [upto] using Nat.floor_le (exp_pos y).le)

theorem big (hl : l ∈ b.L) : y < l := h.high.trans_le (h.supply l hl).2.2.1

theorem good (hl : l ∈ b.L) : Good b.a l := by
  have hp := (h.supply l hl).1
  exact Good.of_factors h.offset h.ypos h.small hp.squarefree (Rough.prime hp (h.big hl))

theorem good_mul (hl : l ∈ b.L) (hd : d ∈ b.s) : Good b.a (l*d) :=
  (h.good hl).mul (h.quadratic.good d hd) (h.sep d hd l hl).symm

theorem mul_rough (hl : l ∈ b.L) (hd : d ∈ b.s) : Rough y (l*d) :=
  (Rough.prime (h.supply l hl).1 (h.big hl)).mul (h.rough d hd)
    (h.good hl).pos (h.quadratic.good d hd).pos

theorem range (hl : l ∈ b.L) (hd : d ∈ b.s) :
    exp y/2 < ((l*d:ℕ):ℝ) ∧ ((l*d:ℕ):ℝ) ≤ exp y := by
  obtain ⟨h₁,h₂⟩ := h.band d hd
  obtain ⟨_,_,h₃,h₄⟩ := h.supply l hl
  have hh : (1/2:ℝ)*(exp y/b.D) < l :=
    (mul_lt_mul_of_pos_right (by norm_num : (1/2:ℝ) < 3/5) h.xp).trans_le h₃
  have hp := h.dp
  rw [Nat.cast_mul]
  constructor
  · have hx : exp y/2 = 1/2*(exp y/b.D)*b.D := by field_simp
    rw [hx]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hh h₁ (by positivity) (hp.trans_le h₁)
  refine (mul_le_mul h₄ h₂.le (by positivity) (mul_nonneg (by norm_num) h.xp.le)).trans ?_
  unfold System.X
  rw [show 7/10*(exp y/b.D)*(4*b.D/3)=14/15*exp y by field_simp;ring]
  linarith [exp_pos y]

theorem phi_lower (hl : l ∈ b.L) (hd : d ∈ b.s) :
    exp y/4 ≤ phi (l*d) :=
  (show exp y/4 ≤ ((l*d:ℕ):ℝ)/2 by linarith [(h.range hl hd).1]).trans
    ((h.good_mul hl hd).half (h.mul_rough hl hd) h.hy h.logs (h.range hl hd).2)

end Frame

end
end
end ConductorCutoffs.Signs
