module

public import ConductorCutoffs.SignDual

/-! # One supporting linear functional works for every step of the transfer -/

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
variable {J : Finset ℕ} {u₁ v₁ : ℕ → ℝ} {w₁ W₁ : ℝ} {p' : ℝ}
variable {wgt Z Y₁ : ℕ → ℝ} {a₁ a₂ : ℝ}
variable {p₀ : ℝ}

def lp (T : Finset ℕ) (Q p : ℝ) (Z : ℕ → ℝ) :=
  ((∑ q ∈ T, (Z q)^p)/Q)^(p⁻¹)

theorem lp_sq (hQ : 0 < Q) (hZ : ∀ i ∈ T, 0 ≤ Z i) (p : ℝ) :
    lp T Q p Z ^2 = Transition.moment T Q p Z := by
  have he := div_nonneg (sum_nonneg fun i hi ↦ rpow_nonneg (hZ i hi) p) hQ.le
  rw [lp,Transition.moment,← rpow_mul_natCast he]
  norm_num [div_eq_mul_inv,mul_comm]

theorem budget_rpow (hQ : 0 < Q) (hT : T ⊆ box Q) (ha : 1/2 ≤ u) (hb : u ≤ 1)
    (hZ : ∀ i ∈ T, 0 ≤ Z i) (ht : ∑ i ∈ T, Z i = Q) :
    Dual T Q (fun i ↦ Z i ^ (1-u)) := by
  refine ⟨hQ,hT,fun i hi ↦ rpow_nonneg (hZ i hi) _,?_⟩
  have hw (i : ℕ) (hi : i ∈ T) : (Z i ^ (1-u))^2 ≤ 1 + Z i := by
    have hz := hZ i hi
    rw [← rpow_mul_natCast hz]
    push_cast
    rcases le_total (Z i) 1 with h|h
    · exact (rpow_le_one hz h (by linarith)).trans (le_add_of_nonneg_right hz)
    exact (rpow_le_rpow_of_exponent_le h (by linarith : (1-u)*2 ≤ 1)).trans
      (by rw [rpow_one];linarith)
  refine (sum_le_sum hw).trans ?_
  rw [sum_add_distrib,ht,sum_const,nsmul_eq_mul,mul_one]
  linarith [(Nat.cast_le.mpr (card_le_card hT)).trans (card_box hQ.le)]

theorem dual_le (hQ : 0 < Q) (hp : 0 < p₀) (h₁ : p₀⁻¹ ≤ 1)
    (hZ : ∀ i ∈ T, 0 ≤ Z i) (ht : ∑ i ∈ T, Z i = Q) (hF : ∀ i ∈ T, 0 ≤ F i) :
    eval T Q (fun i ↦ Z i ^ (1-p₀⁻¹)) F ≤ lp T Q p₀ F := by
  have hn (i : ℕ) (hi : i ∈ T) := rpow_nonneg (hF i hi) p₀
  have hw := Transition.holder hn hZ (inv_pos.mpr hp) h₁
  rw [ht,show 1-p₀⁻¹ = 1+(-p₀⁻¹) by ring,rpow_add hQ,rpow_neg hQ.le,rpow_one] at hw
  rw [eval,lp,div_rpow (sum_nonneg hn) hQ.le,div_le_iff₀ hQ]
  refine Eq.trans_le (sum_congr rfl fun i hi ↦ ?_) (hw.trans_eq (by ring))
  rw [rpow_rpow_inv (hF i hi) hp.ne',mul_comm,sub_eq_add_neg]

theorem dual_vector (hQ : 0 < Q) (hT : T ⊆ box Q) (hp : 1 ≤ p₀) (hp' : p₀ ≤ 2)
    (hF : ∀ i ∈ T, 0 ≤ F i) (hL : 0 < lp T Q p₀ F) :
    ∃ wgt, Dual T Q wgt ∧ eval T Q wgt F = lp T Q p₀ F ∧
      ∀ Z : ℕ → ℝ, (∀ i ∈ T, 0 ≤ Z i) → eval T Q wgt Z ≤ lp T Q p₀ Z := by
  let V := (∑ i ∈ T, (F i)^p₀)/Q
  let W := fun i ↦ (F i)^p₀ / V
  have h₀ := zero_lt_one.trans_le hp
  have hv : 0 < V := by
    have hh : 0 ≤ V := div_nonneg (sum_nonneg fun i hi ↦ rpow_nonneg (hF i hi) _) hQ.le
    refine hh.lt_of_ne (fun he ↦ hL.ne ?_)
    change 0 = V ^ p₀⁻¹
    rw [← he,Real.zero_rpow (inv_pos.mpr h₀).ne']
  have hn (i : ℕ) (hi : i ∈ T) : 0 ≤ W i := div_nonneg (rpow_nonneg (hF i hi) _) hv.le
  have he : ∑ i ∈ T, W i = Q := by
    unfold W
    rw [← Finset.sum_div,div_eq_iff hv.ne']
    unfold V
    rw [mul_div_cancel₀ _ hQ.ne']
  have h₁ := inv_le_one_of_one_le₀ hp
  have h₂ : 1/2 ≤ p₀⁻¹ := by rw [← one_div p₀];exact one_div_le_one_div_of_le h₀ hp'
  refine ⟨_,budget_rpow hQ hT h₂ h₁ hn he,?_,fun Z hZ ↦ dual_le hQ h₀ h₁ hn he hZ⟩
  have hx (i : ℕ) (hi : i ∈ T) : W i ^ (1-p₀⁻¹)*F i = W i * V^p₀⁻¹ := by
    have hs : F i = (W i * V) ^ p₀⁻¹ := by
      unfold W
      rw [div_mul_cancel₀ _ hv.ne',rpow_rpow_inv (hF i hi) h₀.ne']
    rw [hs,mul_rpow (hn i hi) hv.le,← mul_assoc,← rpow_add_of_nonneg (hn i hi)
      (sub_nonneg.mpr h₁) (inv_pos.mpr h₀).le,sub_add_cancel,rpow_one]
  rw [eval,sum_congr rfl hx,← sum_mul,he,mul_div_cancel_left₀ _ hQ.ne']
  rfl

end
end
end ConductorCutoffs.Signs
