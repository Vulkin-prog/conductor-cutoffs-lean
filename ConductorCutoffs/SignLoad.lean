module

public import ConductorCutoffs.SignCoefficient
public import ConductorCutoffs.PrimitiveMultiplier

/-! # Two-sided comparison with positive incidence sums -/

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

def index (b : System y) (q l : ℕ) := b.s.filter fun d ↦ l*d ∣ q

def load (b : System y) (q l : ℕ) := ∑ d ∈ index b q l, b.γ d

def loadSum (b : System y) (q : ℕ) := ∑ l ∈ b.L, (load b q l)^2

def factor (b : System y) (Q : ℝ) (q : ℕ) := Mq b q / b.M * (Q/q)

theorem pickup_formula (b : System y) (q l : ℕ) :
    -pickup b q l = ∑ d ∈ index b q l,
      b.γ d * (-hit q (exp y) (l*d) * √(phi (l*d))) := by
  rw [pickup,← sum_neg_distrib,index,sum_filter]
  exact sum_congr rfl fun d _ ↦ by by_cases hd : l*d ∣ q <;> simp [hit,hd]

namespace Frame

variable (h : Frame P θ κ c b)

include h

theorem load_nn (q l : ℕ) : 0 ≤ load b q l :=
  sum_nonneg fun d hd ↦ (h.coef d (mem_filter.mp hd).1).le

theorem pickup_nn (q l : ℕ) : 0 ≤ -pickup b q l := by
  rw [pickup_formula]
  apply sum_nonneg
  intro d hd
  rw [hit,ite_eq_left (mem_filter.mp hd).2]
  exact mul_nonneg (h.coef d (mem_filter.mp hd).1).le
    (mul_nonneg (neg_nonneg.mpr (mult_nonpos ..)) (sqrt_nonneg _))

theorem pickup_le (hl : l ∈ b.L) (q : ℕ) :
    pickup b q l ^ 2 ≤ exp y * load b q l ^2 := by
  have he : -pickup b q l ≤ load b q l * √(exp y) := by
    rw [pickup_formula,load,sum_mul]
    refine sum_le_sum fun d hd ↦ ?_
    obtain ⟨hs,hq⟩ := mem_filter.mp hd
    rw [hit,ite_eq_left hq]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (sqrt_nonneg _)
      ((neg_le_abs _).trans (multiplier_abs ..))).trans
      (sqrt_le_sqrt ((phi_le (l*d)).trans (h.range hl hs).2))) (h.coef d hs).le
  simpa only [neg_sq,mul_pow,sq_sqrt (exp_pos y).le,mul_comm (exp y)]
    using pow_le_pow_left₀ (h.pickup_nn q l) he 2

theorem pickup_ge (hl : l ∈ b.L) (hq : 0 < q) (hp : p.Prime) (hb : (p:ℝ) ≤ y)
    (hd : p ∣ q) :
    exp y/(4*(p:ℝ)^2) * load b q l ^2 ≤ pickup b q l ^ 2 := by
  have he : load b q l * ((p:ℝ)⁻¹ * √(exp y/4)) ≤ -pickup b q l := by
    rw [pickup_formula,load,sum_mul]
    refine sum_le_sum fun d hh ↦ ?_
    obtain ⟨hs,hq'⟩ := mem_filter.mp hh
    have hg := (h.good_mul hl hs).pos
    have ht := (small_coprime hp.pos hb (h.mul_rough hl hs) hg).symm
    have hw := h.range hl hs
    have hu := hit_lower hw.1 hw.2 hq hp hd (hp.coprime_iff_not_dvd.mp ht) hq'
    exact mul_le_mul_of_nonneg_left (mul_le_mul hu (sqrt_le_sqrt (h.phi_lower hl hs))
      (sqrt_nonneg _) ((by positivity : 0 ≤ (p:ℝ)⁻¹).trans hu)) (h.coef d hs).le
  have hh := pow_le_pow_left₀ (mul_nonneg (h.load_nn q l) (by positivity)) he 2
  rw [neg_sq,mul_pow,mul_pow,sq_sqrt (by positivity : 0 ≤ exp y/4),inv_pow] at hh
  exact le_trans (le_of_eq (by ring)) hh

theorem amplitude_eq (_hQ : 0 < Q) (hq : q ∈ box Q) :
    amplitude b Q q = factor b Q q ^2 / b.count * ∑ l ∈ b.L, pickup b q l ^2 := by
  have hu := pos_box hq
  have hp := h.mp
  have hn := h.np
  have hc := h.cp
  rw [amplitude,mul_sum,mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [mainTerm,stretch,factor,div_pow,mul_pow,sq_sqrt hp.le,mul_pow (Mq b q * b.N / _)]
  simp only [div_pow,mul_pow,h.C_sq]
  field_simp

theorem factor_le (hQ : 0 < Q) (hq : q ∈ box Q) : factor b Q q ≤ 2 := by
  have hn := pos_box hq
  have hs : 0 ≤ Mq b q := Nat.cast_nonneg _
  exact (mul_le_of_le_one_right (div_nonneg hs h.mp.le)
    ((div_le_one (by positivity : (0:ℝ)<q)).mpr ((mem_box hQ.le).mp hq).1.le)).trans
      ((div_le_iff₀ h.mp).mpr (h.Mq_top q))

theorem factor_nn (hQ : 0 < Q) (q : ℕ) : 0 ≤ factor b Q q :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) h.mp.le) (by positivity)

theorem factor_ge (hQ : 0 < Q) (hq : q ∈ box Q) (hr : 0 < ρ)
    (ht : ρ*(b.M/y) ≤ Mq b q) : ρ/(2*y) ≤ factor b Q q := by
  have hn := pos_box hq
  have hy := h.yp
  have hm := h.mp
  have he : 1/2 ≤ Q/(q:ℝ) := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<q)]
    linarith [le_box hQ.le hq]
  calc
    _ = ρ*(b.M/y)/b.M*(1/2) := by field_simp
    _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right ht hm.le) he (by norm_num)
      (div_nonneg (Nat.cast_nonneg _) hm.le)

theorem amp_top (hQ : 0 < Q) (hq : q ∈ box Q) :
    amplitude b Q q ≤ 4 / b.count * (exp y * loadSum b q) := by
  rw [h.amplitude_eq hQ hq,loadSum,mul_sum (a := exp y)]
  exact mul_le_mul (div_le_div_of_nonneg_right
    ((pow_le_pow_left₀ (h.factor_nn hQ q) (h.factor_le hQ hq) 2).trans_eq (by norm_num))
      h.cp.le) (sum_le_sum fun l hl ↦ h.pickup_le hl q) (by positivity)
    (div_nonneg (by norm_num) h.cp.le)

theorem amp_bottom (hQ : 0 < Q) (hq : q ∈ box Q) (hp : p.Prime) (hb : (p:ℝ) ≤ y)
    (hd : p ∣ q) (hr : 0 < ρ) (ht : ρ*(b.M/y) ≤ Mq b q) :
    (ρ/(2*y))^2 / b.count * (exp y/(4*(p:ℝ)^2) * loadSum b q) ≤ amplitude b Q q := by
  have hy := h.yp
  rw [h.amplitude_eq hQ hq,loadSum,mul_sum (a := exp y/(4*(p:ℝ)^2))]
  exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (h.factor_ge hQ hq hr ht) 2) h.cp.le)
    (sum_le_sum fun l hl ↦ h.pickup_ge hl (pos_box hq) hp hb hd) (by positivity)
    (div_nonneg (sq_nonneg _) h.cp.le)

end Frame

end
end
end ConductorCutoffs.Signs
