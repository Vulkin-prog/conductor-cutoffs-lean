module

public import ConductorCutoffs.SignCarriers

/-! # Expanding the square over all ordered pairs of indices -/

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
open Profiles hiding gap
open Cells
variable {O : Set (Profile ι)} {J : ℕ → Prop} {i t u₁ w₁ : ℕ} {C : ℝ}
variable {ρ₀ : ℝ}

def multiple (T : Finset ℕ) (p : ℕ) := T.filter (fun q ↦ p ∣ q)

theorem load_expand (b : System y) (q l : ℕ) :
    load b q l ^ 2 = ∑ d ∈ b.s, ∑ e ∈ b.s,
      if l*d ∣ q ∧ l*e ∣ q then b.γ d*b.γ e else 0 := by
  rw [load,sq,sum_mul]
  simp only [mul_sum,index,sum_filter]
  refine sum_congr rfl fun d _ ↦ ?_
  by_cases hd : l*d ∣ q
  · simp only [hd,ite_true,true_and,mul_ite,mul_zero]
  simp only [hd,ite_false,false_and,sum_const_zero]

theorem load_cross (b : System y) (T : Finset ℕ) (p l : ℕ) :
    ∑ q ∈ multiple T p, load b q l ^2 =
      ∑ d ∈ b.s, ∑ e ∈ b.s, (carriers T p l d e).card * (b.γ d*b.γ e) := by
  simp only [load_expand]
  rw [sum_comm]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [← sum_filter,multiple,filter_filter,sum_const,nsmul_eq_mul]
  rfl

theorem Frame.cross_one (h : Frame P θ κ c b) (H : Cover b T p Q η ρ₀) (hl : l ∈ b.L) :
    ρ₀*(Q/y)*Resonator.close b.s b.γ y b.σ η ≤
      exp y * ∑ q ∈ multiple T p, load b q l ^2 := by
  rw [load_cross,Resonator.close,mul_sum,mul_sum]
  refine sum_le_sum fun d hd ↦ ?_
  rw [mul_sum,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (near y b.σ η d) b.s)
    (fun e he _ ↦ mul_nonneg (exp_pos y).le (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (h.coef d hd).le (h.coef e he).le))))
  refine sum_le_sum fun e he ↦ ?_
  obtain ⟨he,hn⟩ := mem_filter.mp he
  rw [pair,one_pow,mul_one]
  convert mul_le_mul_of_nonneg_right (H l hl d hd e he hn) (mul_nonneg (h.coef d hd).le
    (h.coef e he).le) using 1 <;> ring

theorem Frame.cross (h : Frame P θ κ c b) (H : Cover b T p Q η ρ₀) :
    b.count*(ρ₀*(Q/y)*Resonator.close b.s b.γ y b.σ η) ≤
      exp y * ∑ q ∈ multiple T p, loadSum b q := by
  rw [System.count,← nsmul_eq_mul,← sum_const]
  unfold loadSum
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun l hl ↦ h.cross_one H hl

end
end
end ConductorCutoffs.Signs
