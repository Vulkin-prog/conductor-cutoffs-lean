module

public import ConductorCutoffs.SignDiscrepancy
public import FreeNumerator.Norms

/-! # Lemma 7.3. Main coefficient with a uniform power-saving normalized error -/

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

def stretch (b : System y) (Q : ℝ) := √b.M*Q/(b.M*b.N)
def amplitude (b : System y) (Q : ℝ) (q : ℕ) :=
  stretch b Q ^ 2 * ∑ l ∈ b.L, (mainTerm b q l)^2

def Accurate (b : System y) (Q θ ε : ℝ) := ∀ q ∈ box Q, q.Coprime b.a.natAbs →
  ∀ l ∈ b.L, ‖actual b q l - (mainTerm b q l:ℂ)‖ ≤
    √b.M/(Q*√b.count)*exp (((3+θ)/2+ε)*y)

theorem Frame.C_product (h : Frame P θ κ c b) : b.C = √b.M*√b.count := sqrt_mul h.mp.le _

theorem Frame.stretch_pos (h : Frame P θ κ c b) (hQ : 0 < Q) : 0 < stretch b Q :=
  div_pos (mul_pos (sqrt_pos_of_pos h.mp) hQ) (mul_pos h.mp h.np)

theorem Frame.accurate (h : Frame P θ κ c b) (H : Uniform y (ε/4)) (hQ : 0 < Q)
    (hx : Q ≤ b.M*b.N) : Accurate b Q θ ε := by
  intro q hq ha l hl
  have ht := pos_box hq
  let : NeZero q := ⟨ht.ne'⟩
  have hu := h.q_upper hQ.le hx hq
  have hw := h.combined H hu ha hl
  have he : (q:ℂ)*b.C * (actual b q l - (mainTerm b q l:ℂ)) =
      (q:ℂ)*(∑ m ∈ b.T, sampled b q l m) - ((Mq b q * (b.N * pickup b q l):ℝ):ℂ) := by
    have hc : (b.C:ℂ) ≠ 0 := by exact_mod_cast h.root.ne'
    have hp : (q:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [actual,mainTerm]
    push_cast
    field_simp
  rw [← he,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg h.root.le,
    show 4*(ε/4)=ε by ring] at hw
  have hp := h.mp
  have hc := h.cp
  have hr := h.root
  have he' : (0:ℝ) < q := by exact_mod_cast ht
  apply le_of_mul_le_mul_left _ (mul_pos he' hr)
  refine hw.trans ?_
  calc
    _ = Q * b.C * (√b.M/(Q*√b.count)*exp (((3+θ)/2+ε)*y)) := by
      rw [h.C_product]
      have hcp := sqrt_pos_of_pos hc
      field_simp
      rw [sq_sqrt hp.le]
    _ ≤ _ := by
      have hh := ((mem_box hQ.le).mp hq).1.le
      gcongr

theorem main_coefficient (P : Classes ι) (θ κ c : ℝ) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ {b : System y}, Frame P θ κ c b →
      ∀ {Q : ℝ}, 0 < Q → Q ≤ b.M*b.N → ∀ q ∈ box Q, q.Coprime b.a.natAbs →
      ∀ l ∈ b.L,
        ‖both b.T b.L (fun ω τ ↦ (bit τ l:ℂ) * test b q b.row ω τ) - (mainTerm b q l:ℂ)‖ ≤
          √b.M/(Q*√b.count)*exp (((3+θ)/2+ε)*y) := by
  filter_upwards [uniform_at (show 0 < ε/4 by positivity)] with y H b h Q hQ hx q hq ha l hl
  rw [test_coefficient hl]
  exact h.accurate H hQ hx q hq ha l hl

theorem Accurate.squared (H : Accurate b Q θ ε) (h : Frame P θ κ c b)
    (hQ : 0 < Q) (hq : q ∈ box Q) (ha : q.Coprime b.a.natAbs) :
    stretch b Q ^2 * (∑ l ∈ b.L, ‖actual b q l - (mainTerm b q l:ℂ)‖^2) ≤
      exp ((θ-1+2*ε)*y) := by
  refine (mul_le_mul_of_nonneg_left (sum_le_sum
    (fun l hl ↦ pow_le_pow_left₀ (norm_nonneg _) (H q hq ha l hl) 2)) (sq_nonneg _)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,← System.count,stretch,div_pow,mul_pow,sq_sqrt h.mp.le,
    mul_pow (√b.M / _),div_pow,sq_sqrt h.mp.le,mul_pow Q,sq_sqrt h.cp.le,
    mul_pow b.M,h.N_eq]
  have hm := h.mp
  have hc := h.cp
  have hw : exp (((3+θ)/2+ε)*y)^2 = exp ((θ-1+2*ε)*y) * exp (2*y)^2 := by
    rw [sq,sq,← exp_add,← exp_add,← exp_add]
    ring_nf
  rw [hw]
  field_simp

theorem amplitude_nn (b : System y) (Q : ℝ) (q : ℕ) : 0 ≤ amplitude b Q q :=
  mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem Accurate.conditional (H : Accurate b Q θ ε) (h : Frame P θ κ c b)
    (hQ : 0 < Q) (hq : q ∈ box Q) (ha : q.Coprime b.a.natAbs) :
    √(amplitude b Q q) ≤
      √3 * both b.T b.L (fun ω τ ↦ stretch b Q * ‖test b q b.row ω τ‖) +
        exp ((θ-1+2*ε)*y/2) := by
  let E (l : ℕ) := actual b q l - (mainTerm b q l:ℂ)
  have he : stretch b Q * FreeNumerator.l2 b.L E ≤ exp ((θ-1+2*ε)*y/2) := by
    have hh := sqrt_le_sqrt (H.squared h hQ hq ha)
    rwa [sqrt_mul (sq_nonneg _),Real.sqrt_sq (h.stretch_pos hQ).le,← exp_half] at hh
  have ht := FreeNumerator.l2_add b.L (actual b q) (fun l ↦ -E l)
  have hv : FreeNumerator.l2 b.L (fun l ↦ -E l) = FreeNumerator.l2 b.L E :=
    FreeNumerator.l2_congr (fun _ _ ↦ norm_neg _)
  rw [hv] at ht
  have hw : (fun l ↦ actual b q l + -E l) = fun l ↦ (mainTerm b q l:ℂ) := by
    funext l
    simp [E]
  rw [hw] at ht
  have hn : FreeNumerator.l2 b.L (fun l ↦ (mainTerm b q l:ℂ)) =
      √(∑ l ∈ b.L, (mainTerm b q l)^2) := by
    simp only [FreeNumerator.l2,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [amplitude,sqrt_mul (sq_nonneg _),Real.sqrt_sq (h.stretch_pos hQ).le,← hn,both_mul]
  refine (mul_le_mul_of_nonneg_left ht (h.stretch_pos hQ).le).trans ?_
  rw [mul_add,mul_left_comm (√3)]
  exact add_le_add (mul_le_mul_of_nonneg_left (test_lower b q) (h.stretch_pos hQ).le) he

end
end
end ConductorCutoffs.Signs
