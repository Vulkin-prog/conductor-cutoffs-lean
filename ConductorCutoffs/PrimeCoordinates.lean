module

public import ConductorCutoffs.PrimeUniform

/-! # Logarithmic coordinates for the prime sums -/

namespace ConductorCutoffs.Primes
open MeasureTheory Real Filter Finset
open scoped ENNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

def point (y : ℝ) (p : ℕ) := log (p:ℝ) / log y

def window (P : Set ℕ) (y A B : ℝ) := between P (y^A) (y^B)

def sample (P : Set ℕ) (y A B : ℝ) (f : ℝ → ℝ) :=
  ∑ p ∈ window P y A B, f (point y p) / p

def area (A B : ℝ) (f : ℝ → ℝ) := ∫ x in A..B, f x/x

variable {P : Set ℕ} {y A B C z : ℝ} {p : ℕ} {f : ℝ → ℝ}

theorem mem_window (hy : 0 < y) : p ∈ window P y A B ↔ y^A < p ∧ (p:ℝ) ≤ y^B ∧ p ∈ P :=
  mem_between (by positivity) (by positivity)

theorem point_ge (hy : 1 < y) (hp : y ≤ p) : 1 ≤ point y p :=
  (one_le_div (log_pos hy)).mpr (log_le_log (zero_lt_one.trans hy) hp)

theorem point_mem (hy : 1 < y) (hp : p ∈ window P y A B) : point y p ∈ Set.Ioc A B := by
  have hy' := zero_lt_one.trans hy
  obtain ⟨hl,hu,_⟩ := (mem_window hy').mp hp
  have h1 := log_lt_log (rpow_pos_of_pos hy' A) hl
  have h2 := log_le_log ((rpow_pos_of_pos hy' A).trans hl) hu
  rw [log_rpow hy'] at h1 h2
  exact ⟨(lt_div_iff₀ (log_pos hy)).mpr h1,(div_le_iff₀ (log_pos hy)).mpr h2⟩

theorem point_iff (hy : 1 < y) (hp : 0 < p) :
    p ∈ window P y A B ↔ point y p ∈ Set.Ioc A B ∧ p ∈ P := by
  have hy' := zero_lt_one.trans hy
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  rw [mem_window hy',Set.mem_Ioc,point,lt_div_iff₀ (log_pos hy),div_le_iff₀ (log_pos hy),
    ← log_rpow hy',← log_rpow hy',log_lt_log_iff (rpow_pos_of_pos hy' _) hp',
    log_le_log_iff hp' (rpow_pos_of_pos hy' _),and_assoc]

theorem sample_split (hy : 1 ≤ y) (hab : A ≤ B) (hbc : B ≤ C) :
    sample P y A C f = sample P y A B f + sample P y B C f := by
  simp only [sample,window]
  rw [← sum_union between_disjoint,between_split (rpow_le_rpow_of_exponent_le hy hab)
    (rpow_le_rpow_of_exponent_le hy hbc)]

theorem sample_bounds (hy : 1 < y) {a b : ℝ} (hf : ∀ t ∈ Set.Icc A B, a ≤ f t ∧ f t ≤ b) :
    a * sumInv P (y^A) (y^B) ≤ sample P y A B f ∧
    sample P y A B f ≤ b * sumInv P (y^A) (y^B) := by
  simp only [sample,window,sumInv,Finset.mul_sum,mul_one_div]
  constructor
  · exact sum_le_sum fun p hp ↦ div_le_div_of_nonneg_right
      (hf _ (Set.Ioc_subset_Icc_self (point_mem hy hp))).1 (Nat.cast_nonneg p)
  · exact sum_le_sum fun p hp ↦ div_le_div_of_nonneg_right
      (hf _ (Set.Ioc_subset_Icc_self (point_mem hy hp))).2 (Nat.cast_nonneg p)

theorem area_finite (ha : 0 < A) (hab : A ≤ B) (hf : ContinuousOn f (Set.Icc A B)) :
    IntervalIntegrable (fun x ↦ f x / x) volume A B :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (hf.div continuousOn_id (fun _ hx ↦ (ha.trans_le hx.1).ne')).integrableOn_Icc

theorem area_const (ha : 0 < A) (hb : 0 < B) (z : ℝ) :
    area A B (fun _ ↦ z) = z * (log B-log A) := by
  simp only [area,div_eq_mul_inv,intervalIntegral.integral_const_mul,
    integral_inv_of_pos ha hb]
  rw [← div_eq_mul_inv,log_div hb.ne' ha.ne']

theorem area_mono {g : ℝ → ℝ} (ha : 0 < A) (hab : A ≤ B)
    (hf : ContinuousOn f (Set.Icc A B)) (hg : ContinuousOn g (Set.Icc A B))
    (h : ∀ t ∈ Set.Icc A B, f t ≤ g t) : area A B f ≤ area A B g :=
  intervalIntegral.integral_mono_on hab (area_finite ha hab hf) (area_finite ha hab hg)
    (fun x hx ↦ div_le_div_of_nonneg_right (h x hx) (ha.le.trans hx.1))

end
end
end ConductorCutoffs.Primes
