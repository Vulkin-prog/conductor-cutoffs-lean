module

public import ConductorCutoffs.LastCollisions

/-! # The mean square over the last prime for a fixed pair -/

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

def spike (θ κ : ℝ) := 1+12/(1-θ)/κ

theorem spike_pos (hθ : θ < 1) (hk : 0 < κ) : 0 < spike θ κ := by
  have hh := sub_pos.mpr hθ
  unfold spike
  positivity

theorem hit_scale (hθ : θ < 1) :
    ∀ᶠ y : ℝ in atTop, exp ((1-θ)/2*y) ≤ 3/5*exp ((1-θ)*y) := by
  filter_upwards [const_small (5/3) (half_pos (sub_pos.mpr hθ))] with y hy
  rw [show (1-θ)*y = (1-θ)/2*y+(1-θ)/2*y by ring,exp_add]
  linarith [mul_le_mul_of_nonneg_right hy (exp_pos ((1-θ)/2*y)).le]

theorem U_prime_point (hp : p.Prime) (hp' : 2 < p) (a : ℤ) (n : ℕ) :
    U a p n ^ 2 ≤ 1 + (if (a:ZMod p) = n then (p:ℝ) else 0) := by
  have h₀ : (3:ℝ) ≤ p := by exact_mod_cast hp'
  have hu : 0 < (p:ℝ)-2 := by linarith
  rw [U,div_pow,sq_sqrt (phi_nn _),phi_prime hp,R_prime hp,div_le_iff₀ hu]
  split_ifs <;> nlinarith

theorem Frame.large_average (h : Frame P θ κ c b)
    (ht : exp ((1-θ)/2*y) ≤ 3/5*exp ((1-θ)*y)) (hm : m ∈ box b.M) (hn : n ∈ box b.N) :
    ∑ l ∈ b.L, U b.a l (m*n)^2 ≤ spike θ κ * y * b.count := by
  let z := b.L.filter fun l ↦ (b.a:ZMod l) = ↑(m*n:ℕ)
  have he (l) (hl : l ∈ b.L) := U_prime_point (h.supply l hl).1
    ((h.good hl).prime (h.supply l hl).1) b.a (m*n)
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hv : ∑ l ∈ z, (l:ℝ) ≤ z.card*b.X := by
    refine le_trans (sum_le_sum (g := fun _ ↦ b.X) ?_) (by simp)
    exact fun _ hl ↦ (h.supply _ (mem_filter.mp hl).1).2.2.2.trans
      (mul_le_of_le_one_left h.xp.le (by norm_num))
  have hh := sub_pos.mpr h.theta
  have hx := h.xp
  have hk := h.kpos
  have hy := h.yp
  have h₀ : b.X ≤ y*b.count/κ := by
    rw [le_div_iff₀ hk]
    have he' := h.many
    rw [← mul_div_assoc,div_le_iff₀ hy] at he'
    linarith
  have h₁ := (hv.trans (mul_le_mul_of_nonneg_right (h.hits hm hn ht) hx.le)).trans
    (mul_le_mul_of_nonneg_left h₀ (by positivity))
  have hc : b.count ≤ y*b.count := le_mul_of_one_le_left h.cp.le h.hy.le
  refine (add_le_add hc h₁).trans_eq ?_
  unfold spike
  ring

end
end
end ConductorCutoffs.Signs
