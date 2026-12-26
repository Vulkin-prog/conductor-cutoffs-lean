module

public import ConductorCutoffs.SignLoad

/-! # The uniform bound (Amax) with an injective divisor count -/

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

def indices (b : System y) (q : ℕ) := b.L.sigma (fun l ↦ index b q l)

namespace Frame

variable (h : Frame P θ κ c b)

include h

theorem inject (hl : l ∈ b.L) (hk : k ∈ b.L) (he : e ∈ b.s) (hh : l*d=k*e) :
    l=k ∧ d=e := by
  have hp := (h.supply l hl).1
  have hd : l ∣ k * e := hh ▸ dvd_mul_right l d
  have hu := (Nat.prime_dvd_prime_iff_eq hp (h.supply k hk).1).mp
    ((h.sep e he l hl).symm.dvd_of_dvd_mul_right hd)
  subst k
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hp.pos hh⟩

theorem indices_le (hq : 0 < q) : (indices b q).card ≤ q.divisors.card := by
  refine card_le_card_of_injOn (fun t ↦ t.1*t.2) (fun u hu ↦ Nat.mem_divisors.mpr
    ⟨(mem_filter.mp (mem_sigma.mp hu).2).2,hq.ne'⟩) ?_
  intro u hu v hv he
  obtain ⟨hu₁,_⟩ := mem_sigma.mp hu
  obtain ⟨hv₁,hv₂⟩ := mem_sigma.mp hv
  obtain ⟨h₁,h₂⟩ := h.inject hu₁ hv₁ (mem_filter.mp hv₂).1 he
  exact Sigma.ext h₁ (heq_of_eq h₂)

theorem load_max (hp : ∀ d ∈ b.s, b.γ d ^2 ≤ A) (ha : 0 ≤ A) (q : ℕ) :
    loadSum b q ≤ ((indices b q).card:ℝ)^2 * A := by
  have he : ∑ l ∈ b.L, load b q l ≤ (indices b q).card * √A := by
    rw [indices,card_sigma,Nat.cast_sum,sum_mul]
    refine sum_le_sum fun l _ ↦ ?_
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun d hd ↦ le_sqrt_of_sq_le (hp d (mem_filter.mp hd).1)
  exact (sum_sq_le_sq_sum_of_nonneg (fun l _ ↦ h.load_nn q l)).trans
    ((pow_le_pow_left₀ (sum_nonneg fun l _ ↦ h.load_nn q l) he 2).trans_eq
      (by rw [mul_pow,sq_sqrt ha]))

theorem max_general (hQ : 0 < Q) (hq : q ∈ box Q) (hA : 0 ≤ A)
    (hp : ∀ d ∈ b.s, b.γ d ^2 ≤ A/b.D) :
    amplitude b Q q ≤ 4/κ*y*((indices b q).card:ℝ)^2*A := by
  have hv := h.load_max hp (div_nonneg hA h.dp.le) q
  have hd := h.dp
  have hc := h.cp
  have hk := h.kpos
  have hy := h.yp
  refine (h.amp_top hQ hq).trans ?_
  calc
    _ ≤ 4/(κ*(b.X/y))*(exp y*(((indices b q).card:ℝ)^2*(A/b.D))) :=
      mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (mul_pos hk (div_pos h.xp hy)) h.many)
        (mul_le_mul_of_nonneg_left hv (exp_pos y).le)
        (mul_nonneg (exp_pos _).le (sum_nonneg fun _ _ ↦ sq_nonneg _)) (by have := h.xp; positivity)
    _ = _ := by
      rw [System.X]
      field_simp

theorem singleton_indices (hs : b.s = {1}) (ht : exp ((1-θ)/2*y) < 3/5*exp ((1-θ)*y))
    (hq : 0 < q) (hu : (q:ℝ) ≤ exp (5*y)) :
    ((indices b q).card:ℝ) ≤ 10/(1-θ) := by
  have he : (indices b q).card ≤ (Euler.large q (exp ((1-θ)/2*y))).card := by
    refine card_le_card_of_injOn (fun t ↦ t.1) ?_ ?_
    · intro u hu
      obtain ⟨hl,hd⟩ := mem_sigma.mp hu
      have hh := h.supply _ hl
      have h₀ : 3/5*exp ((1-θ)*y) ≤ (u.1:ℝ) :=
        ((mul_le_mul_of_nonneg_left h.exp_le (by norm_num : (0:ℝ) ≤ 3/5)).trans hh.2.2.1)
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hh.1,dvd_of_mul_right_dvd (mem_filter.mp hd).2,hq.ne'⟩,ht.trans_le h₀⟩
    intro u hu v hv he
    have hh {w : (l : ℕ) × ℕ} (hw : w ∈ indices b q) : w.2 = 1 :=
      mem_singleton.mp (hs ▸ (mem_filter.mp (mem_sigma.mp hw).2).1)
    exact Sigma.ext he (heq_of_eq ((hh hu).trans (hh hv).symm))
  have hp := sub_pos.mpr h.theta
  have hy := h.yp
  have hl := Euler.card_large hq (one_lt_exp_iff.mpr (by positivity : 0 < (1-θ)/2*y))
  rw [log_exp] at hl
  refine (Nat.cast_le.mpr he).trans ?_
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_right _ hy
  linarith [hl.trans ((log_le_iff_le_exp (by positivity)).mpr hu)]

theorem singleton_max (hs : b.s = {1}) (hp : ∀ d ∈ b.s, b.γ d ^2 ≤ 1/b.D)
    (ht : exp ((1-θ)/2*y) < 3/5*exp ((1-θ)*y))
    (hQ : 0 < Q) (hx : Q ≤ b.M*b.N) (hq : q ∈ box Q) :
    amplitude b Q q ≤ (4/κ*(10/(1-θ))^2)*y := by
  refine (h.max_general hQ hq zero_le_one hp).trans ?_
  rw [mul_one,mul_right_comm (4/κ) y]
  have hy := h.yp
  have hk := h.kpos
  have he := h.singleton_indices hs ht (pos_box hq) (h.q_upper hQ.le hx hq)
  gcongr

end Frame

theorem maximum (P : Classes ι) (θ c : ℝ) (_hk : 0 < κ) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ {b : System y} {Q A : ℝ}, Frame P θ κ c b →
      0 < Q → Q ≤ b.M*b.N → (∀ d ∈ b.s, b.γ d ^2 ≤ exp (A*y)/b.D) →
      ∀ q ∈ box Q, amplitude b Q q ≤ exp ((A+ε)*y) := by
  filter_upwards [poly_small (4/κ) 0 1 (show 0 < ε/2 by positivity),
    divisor_small (show 0 < ε/4 by positivity) (show (0:ℝ)<5 by norm_num)]
    with y hw hh b Q A h hQ hx hp q hq
  simp only [rpow_one,zero_mul,exp_zero,mul_one] at hw
  have ht := (Nat.cast_le.mpr (h.indices_le (pos_box hq))).trans
    (hh (pos_box hq) (h.q_upper hQ.le hx hq))
  refine (h.max_general hQ hq (exp_pos _).le hp).trans ?_
  calc
    _ ≤ exp (ε/2*y)*exp (ε/4*y)^2*exp (A*y) := by
      have hy := h.yp
      gcongr
    _ = _ := by rw [sq,← exp_add,← exp_add,← exp_add]; ring_nf

end
end
end ConductorCutoffs.Signs
