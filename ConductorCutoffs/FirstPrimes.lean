module

public import ConductorCutoffs.SignConductors

/-! # Prime first indices surviving an arbitrary modulus -/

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

def survivors (b : System y) (q : ℕ) := b.T.filter fun m ↦ m.Coprime q
def lost (b : System y) (q : ℕ) := b.T.filter fun m ↦ ¬ m.Coprime q
def Mq (b : System y) (q : ℕ) := ((survivors b q).card:ℝ)

theorem Frame.N_eq (h : Frame P θ κ c b) : b.N = exp (2*y) := by
  have _ := h.yp
  rw [System.N,sq,← exp_add,two_mul]

theorem Frame.q_upper (h : Frame P θ κ c b) (hQ : 0 ≤ Q) (hx : Q ≤ b.M*b.N)
    (hq : q ∈ box Q) : (q:ℝ) ≤ exp (5*y) := by
  have hu := h.ypos
  have hh : 2 ≤ exp y := by linarith [add_one_le_exp y]
  refine (le_box hQ hq).trans ((mul_le_mul_of_nonneg_left hx two_pos.le).trans ?_)
  rw [h.N_eq,show 5*y = y+(2*y+2*y) by ring,exp_add,exp_add]
  exact mul_le_mul hh (mul_le_mul_of_nonneg_right h.top (exp_pos _).le)
    (mul_nonneg h.mp.le (exp_pos _).le) (exp_pos _).le

theorem Frame.lcm_upper (h : Frame P θ κ c b)
    (hu : (q:ℝ) ≤ exp (5*y)) (hf : (f:ℝ) ≤ exp y) (hq : 0 < q) (hp : 0 < f) :
    (q.lcm f:ℝ) ≤ exp (6*y) := by
  have _ := h.yp
  refine (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.mul_pos hq hp) (Nat.lcm_dvd_mul ..))).trans ?_
  rw [Nat.cast_mul,show 6*y=5*y+y by ring,exp_add]
  exact mul_le_mul hu hf (by positivity) (exp_pos _).le

theorem Frame.lost_card (h : Frame P θ κ c b) (hq : 0 < q) (hu : (q:ℝ) ≤ exp (5*y)) :
    ((lost b q).card:ℝ) ≤ 5 := by
  have hv : 1 < exp y := one_lt_exp_iff.mpr h.yp
  have he : lost b q ⊆ Euler.large q (exp y) := by
    intro m hm
    obtain ⟨hl,hh⟩ := mem_filter.mp hm
    obtain ⟨hw,hp⟩ := first_mem hl
    have hd : m ∣ q := Classical.byContradiction fun ht ↦ hh (hp.coprime_iff_not_dvd.mpr ht)
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hq.ne'⟩,
      h.middle.trans_lt ((mem_box h.mp.le).mp hw).1⟩
  have ha := Euler.card_large hq hv
  rw [log_exp] at ha
  exact (Nat.cast_le.mpr (card_le_card he)).trans (le_of_mul_le_mul_right
    (ha.trans ((log_le_iff_le_exp (by positivity)).mpr hu)) h.yp)

theorem Frame.Mq_top (h : Frame P θ κ c b) (q : ℕ) : Mq b q ≤ 2*b.M :=
  (Nat.cast_le.mpr (card_filter_le ..)).trans h.Tcard

theorem many_first (P : Classes ι) (θ κ c : ℝ) :
    ∃ ρ, 0 < ρ ∧ ∀ᶠ y : ℝ in atTop, ∀ {b : System y}, Frame P θ κ c b →
      ∀ {q : ℕ}, 0 < q → (q:ℝ) ≤ exp (5*y) → ρ*(b.M/y) ≤ Mq b q := by
  obtain ⟨ρ,hρ,hh⟩ := all_density.many one_pos one_pos (by norm_num : (1:ℝ)<2)
    one_pos one_pos (by norm_num : (0:ℝ)<2) 1
  refine ⟨ρ/2,half_pos hρ,?_⟩
  filter_upwards [hh,poly_small (10/ρ) 0 1 one_pos] with y H he b h q hq hu
  have hy := h.yp
  have hs : between {p : ℕ | p.Prime} (1*b.M) (2*b.M) ⊆ b.T := by
    intro m hm
    rw [one_mul,mem_between h.mp.le (by linarith [h.mp])] at hm
    exact mem_filter.mpr ⟨(mem_box h.mp.le).mpr ⟨hm.1,hm.2.1⟩,hm.2.2⟩
  have hn := (H b.M (by simpa using h.middle) h.top).2.trans (Nat.cast_le.mpr (card_le_card hs))
  have hd : Mq b q + ((lost b q).card:ℝ) = b.T.card := by
    unfold Mq survivors lost
    exact_mod_cast card_filter_add_card_filter_not (s := b.T) (fun m ↦ m.Coprime q)
  simp only [rpow_one,zero_mul,exp_zero,mul_one,one_mul] at he
  have hel : 10 ≤ ρ*(b.M/y) := by
    rw [← mul_div_assoc,le_div_iff₀ hy]
    rw [div_mul_eq_mul_div,div_le_iff₀ hρ] at he
    linarith [mul_le_mul_of_nonneg_right h.middle hρ.le]
  linarith [h.lost_card hq hu]

end
end
end ConductorCutoffs.Signs
