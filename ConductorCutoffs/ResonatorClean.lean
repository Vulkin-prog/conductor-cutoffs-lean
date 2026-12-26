module

public import ConductorCutoffs.ResonatorCosts

/-! # Simultaneous selection after removing zero coefficients -/

namespace ConductorCutoffs.Resonator
open Real Finset Filter Primes
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {s a b : Finset ℕ} {m n p : ℕ} {R : ℕ → ℝ} {y z : ℝ}
variable {η B C σ θ t A D ε : ℝ}
variable {ι : Type*} {P : Classes ι}
variable {F K L h c δ : ℝ} {T : Finset (ℕ → ℝ)}

def positive (a : Finset ℕ) (x : ℕ → ℝ) := a.filter (fun m ↦ 0 < x m)

theorem form_positive (a : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ m ∈ a, 0 ≤ x m) :
    Gram.form (positive a x) x = Gram.form a x := by
  have he (m) (hm : m ∈ a \ positive a x) : x m = 0 := by
    obtain ⟨hl,hu⟩ := Finset.mem_sdiff.mp hm
    exact (le_of_not_gt (fun h ↦ hu (mem_filter.mpr ⟨hl,h⟩))).antisymm (hx _ hl)
  unfold Gram.form Gram.bilinear
  apply sum_subset_zero_on_sdiff (filter_subset _ _)
  · intro m hm
    simp [he m hm]
  intro m _
  apply sum_subset_zero_on_sdiff (filter_subset _ _)
  · intro n hn
    simp [he n hn]
  exact fun _ _ ↦ rfl

structure Data (P : Classes ι) (y B C K L : ℝ) (s : Finset ℕ) (R : ℕ → ℝ)
    : Prop extends Window P y B C s R where
  size_bound : size s R ≤ 2*S y^2
  total_lower : L*S y ≤ total s R
  total_upper : total s R ≤ K*S y

def clean (s : Finset ℕ) (R : ℕ → ℝ) (T : Finset (ℕ → ℝ)) (y δ : ℝ) :=
  positive (retained s R T (δ*S y^2)) (coeff s R)

theorem clean_sub (s : Finset ℕ) (R : ℕ → ℝ) (T : Finset (ℕ → ℝ)) (y δ : ℝ) :
    clean s R T y δ ⊆ support s :=
  (filter_subset _ _).trans (filter_subset _ _)

theorem clean_lower (C K : ℝ) (hd : 0 < δ) (he : 0 < ε) (N : ℕ) :
    ∀ᶠ y : ℝ in atTop, ∀ {P : Classes ι} {B L : ℝ} {s : Finset ℕ} {R : ℕ → ℝ},
      Data P y B C K L s R → ∀ {T : Finset (ℕ → ℝ)}, T.card ≤ N →
      (∀ f ∈ T, ∀ p ∈ s, |f p| ≤ 1) →
      exp ((L/(1+ε))*S y)/2 ≤ Gram.form (clean s R T y δ) (coeff s R) := by
  obtain ⟨t,ht,ht',hu⟩ := discard_small hd K N
  filter_upwards [hu,small_all C he,small_all C (sq_pos_of_pos ht),
    eventually_gt_atTop 1] with y H he' hs hy P B L s R h T hn hf
  have h₁ (p) (hp : p ∈ s) : R p^2 ≤ t^2 :=
    (le_add_of_nonneg_right (h.gain_nn hp)).trans ((h.small hy hp).trans hs)
  have h₂ := h.retain T (δ*S y^2) ht.le ht' hf h₁
  have h₃ := H (size s R) (total s R) h.size_bound h.total_upper
  have h₄ := h.lower zero_le_one (ε := ε)
    (fun p hp ↦ by rw [one_mul]; exact (h.small hy hp).trans he')
  rw [one_mul,pairSum_one] at h₄
  rw [clean,form_positive (retained s R T (δ*S y^2)) (coeff s R) (fun _ hm ↦ h.nonneg (mem_filter.mp hm).1)]
  have he'' := add_pos zero_lt_one he
  have h₅ : exp (L/(1+ε)*S y) ≤ Gram.form (support s) (coeff s R) := by
    rw [div_mul_eq_mul_div]
    exact (exp_le_exp.mpr (div_le_div_of_nonneg_right h.total_lower he''.le)).trans h₄
  have h₆ := (one_le_exp_iff.mpr (div_nonneg h.total_nn he''.le)).trans h₄
  have h₇ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr hn)
    (exp_pos (2*t^2*size s R+2*total s R-t*(δ*S y^2))).le) (by norm_num : (0:ℝ) ≤ 2)
  linarith only [h₂,h₃,h₅,h₆,h₇]

end
end
end ConductorCutoffs.Resonator
