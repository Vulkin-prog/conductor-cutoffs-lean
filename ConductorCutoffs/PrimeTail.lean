module

public import ConductorCutoffs.PrimeContinuous

/-! # Uniform tails of logarithmically weighted prime sums -/

namespace ConductorCutoffs.Primes
open MeasureTheory Real Filter Finset
open scoped ENNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {P : Set ℕ} {y A B b C D : ℝ} {f : ℝ → ℝ}

theorem sample_mono_end (hy : 1 < y) (ha : 1 ≤ A) (hf : ∀ x, 1 ≤ x → 0 ≤ f x)
    (hbc : B ≤ C) : sample P y A B f ≤ sample P y A C f := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    have hu := zero_lt_one.trans hy
    obtain ⟨hl,hh,hp'⟩ := (mem_window hu).mp hp
    exact (mem_window hu).mpr ⟨hl,hh.trans (rpow_le_rpow_of_exponent_le hy.le hbc),hp'⟩
  · intro p hp _
    exact div_nonneg (hf _ (ha.trans (point_mem hy hp).1.le)) (Nat.cast_nonneg _)

theorem sample_dyad (hy : 1 < y) (ha : 1 ≤ A) (hf : ∀ x, 1 ≤ x → 0 ≤ f x)
    (hg : ∀ x, 1 ≤ x → f x ≤ D/x) (hd : 0 ≤ D)
    (h : sumInv P (y^A) (y^(2*A)) ≤ C) :
    sample P y A (2*A) f ≤ D*C/A := by
  have hp := zero_lt_one.trans_le ha
  have h1 := (sample_bounds (P := P) (A := A) (B := 2*A) (a := 0) (b := D/A) hy
    (f := f) fun t ht ↦ ⟨hf t (ha.trans ht.1),(hg t (ha.trans ht.1)).trans
      (div_le_div_of_nonneg_left hd hp ht.1)⟩).2
  exact h1.trans ((mul_le_mul_of_nonneg_left h (div_nonneg hd hp.le)).trans_eq (by ring))

theorem sample_tail_bound (hy : 1 < y) (ha : 1 ≤ A) (hf : ∀ x, 1 ≤ x → 0 ≤ f x)
    (hg : ∀ x, 1 ≤ x → f x ≤ D/x) (hd : 0 ≤ D) (hc : 0 ≤ C)
    (h : ∀ a : ℝ, 1 ≤ a → sumInv P (y^a) (y^(2*a)) ≤ C) (B : ℝ) :
    sample P y A B f ≤ 2*D*C/A := by
  have hp := zero_lt_one.trans_le ha
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
    |>.atTop_mul_const hp).eventually (eventually_ge_atTop B)).exists
  have hi : ∀ n : ℕ, ∀ a : ℝ, 1 ≤ a → sample P y a (2^n*a) f ≤ 2*D*C/a := by
    intro m
    induction m with
    | zero =>
      intro a hh
      have := zero_lt_one.trans_le hh
      simp only [pow_zero,one_mul,sample,window,between,Ioc_self,filter_empty,sum_empty]
      positivity
    | succ m ih =>
      intro a hh
      have hl := zero_lt_one.trans_le hh
      have hu : 2*a ≤ 2^m*(2*a) := le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (by norm_num))
      rw [pow_succ,mul_assoc,sample_split hy.le (by linarith : a ≤ 2*a) hu]
      refine (add_le_add (sample_dyad hy hh hf hg hd (h a hh))
        (ih _ (by linarith : 1 ≤ 2*a))).trans_eq ?_
      field_simp
      ring
  exact (sample_mono_end hy ha hf hn).trans (hi n _ ha)

def dyadCost (b : ℝ) := 2 + (b+1)*log 2

theorem dyadCost_nonneg (hb : 0 ≤ b) : 0 ≤ dyadCost b :=
  add_nonneg (by norm_num) (mul_nonneg (by positivity) (log_nonneg (by norm_num)))

theorem Density.dyads (hd : Density P b) :
    ∀ᶠ y : ℝ in atTop, ∀ a : ℝ, 1 ≤ a → sumInv P (y^a) (y^(2*a)) ≤ dyadCost b := by
  filter_upwards [hd.windows one_pos] with y hy a ha
  have hl := zero_lt_one.trans_le ha
  have h := (abs_le.mp (hy a (2*a) ha (by linarith))).2
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) hl.ne'] at h
  unfold dyadCost
  linarith

theorem Density.tail (hp : Density P b) (hb : 0 ≤ b)
    (hf : ∀ x, 1 ≤ x → 0 ≤ f x) (hg : ∀ x, 1 ≤ x → f x ≤ D/x) (hd : 0 ≤ D) :
    ∀ᶠ y : ℝ in atTop, ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ,
      sample P y A B f ≤ 2*D*dyadCost b/A := by
  filter_upwards [hp.dyads,eventually_gt_atTop (1:ℝ)] with y h hy A ha B
  exact sample_tail_bound hy ha hf hg hd (dyadCost_nonneg hb) h B

end
end
end ConductorCutoffs.Primes
