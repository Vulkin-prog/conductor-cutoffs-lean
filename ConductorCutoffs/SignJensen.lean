module

public import ConductorCutoffs.SignExpectation

/-! # Power moments of a nonnegative vector sum -/

namespace ConductorCutoffs.Cube
open Real Finset Filter
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {s t x z : Finset ℕ} {u v : ℕ → ℝ} {i j r : ℕ}
variable {α β : Type*}

variable {F : ℕ → Sample → ℝ} {a : ℕ → ℝ} {C : ℝ}

theorem Legal.sum_moment (h : Legal s u) (ha : ∀ i ∈ t, 0 ≤ a i)
    (hf : ∀ i ∈ t, ∀ x, 0 ≤ F i x) (hz : ∀ i ∈ t, a i = 0 → ∀ x, F i x = 0)
    (hc : 0 ≤ C) (hm : ∀ i ∈ t, E s u (fun x ↦ F i x ^ r) ≤ (C*a i)^r) :
    E s u (fun x ↦ (∑ i ∈ t, F i x)^r) ≤ (C*(∑ i ∈ t, a i))^r := by
  let V := ∑ i ∈ t, a i
  have hn : 0 ≤ V := sum_nonneg ha
  rcases hn.eq_or_lt with he|hp
  · have hh (x : Sample) : ∑ i ∈ t, F i x = 0 :=
      sum_eq_zero fun i hi ↦ hz i hi ((sum_eq_zero_iff_of_nonneg ha).mp he.symm i hi) x
    simp only [hh,E_const,← show V = ∑ i ∈ t, a i from rfl,← he,mul_zero,le_refl]
  let w := fun i ↦ a i / V
  have hw (i) (hi : i ∈ t) : 0 ≤ w i := div_nonneg (ha i hi) hp.le
  have hw' : ∑ i ∈ t, w i = 1 := by rw [show (∑ i ∈ t,w i) = V/V from (Finset.sum_div ..).symm,
      div_self hp.ne']
  have hb (x : Sample) : (∑ i ∈ t, F i x)^r ≤
      ∑ i ∈ t, w i * ((V * F i x / a i)^r) := by
    have hh := (convexOn_pow (𝕜 := ℝ) r).map_sum_le (p := fun i ↦ V * F i x / a i) hw hw'
      (fun i hi ↦ div_nonneg (mul_nonneg hp.le (hf _ hi _)) (ha _ hi))
    simp only [smul_eq_mul] at hh
    refine le_trans (le_of_eq ?_) hh
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    unfold w
    rcases (ha i hi).eq_or_lt with he|hi'
    · rw [hz i hi he.symm,← he];simp
    field_simp
  have he (i) (hi : i ∈ t) :
      E s u (fun x ↦ (V*F i x/a i)^r) ≤ (C*V)^r := by
    rcases (ha i hi).eq_or_lt with he|hi'
    · simp only [← he,div_zero,E_const]
      exact pow_le_pow_left₀ le_rfl (by positivity) _
    simp only [div_pow,mul_pow,E_div,E_mul]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hm i hi) (by positivity))
      (by positivity : 0 ≤ a i^r)).trans_eq ?_
    rw [mul_pow]
    field_simp
  refine (h.mono (fun x _ ↦ hb x)).trans ?_
  rw [E_sum]
  refine le_trans (sum_le_sum (g := fun i ↦ w i*(C*V)^r) ?_) ?_
  · intro i hi
    rw [E_mul]
    exact mul_le_mul_of_nonneg_left (he i hi) (hw i hi)
  rw [← sum_mul,hw',one_mul]

end
end
end ConductorCutoffs.Cube
