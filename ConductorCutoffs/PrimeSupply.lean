module

public import ConductorCutoffs.PrimeClasses

/-! # Counting primes in proportional intervals inside a class -/

namespace ConductorCutoffs.Primes
open MeasureTheory Real Filter Finset
open scoped ENNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} {P : Set ℕ} {b x y z u v t A B C D θ σ δ η ε : ℝ} {n p q : ℕ}

theorem between_count (h : u ≤ v) :
    ((between P u v).card : ℝ) = count P v - count P u := by
  have he : initial P v = initial P u ∪ between P u v := by
    ext n
    have hu := Nat.floor_mono h
    simp only [initial,between,mem_union,mem_filter,mem_Icc,mem_Ioc]
    grind
  have hd : Disjoint (initial P u) (between P u v) :=
    disjoint_left.mpr fun _ hp hq ↦
      ((mem_Ioc.mp (mem_filter.mp hq).1).1.not_ge (mem_Icc.mp (mem_filter.mp hp).1).2)
  rw [count,count,he,card_union_of_disjoint hd,Nat.cast_add]
  ring

theorem Density.fixed (hd : Density P b) (hu : 0 < u) :
    Tendsto (fun x : ℝ ↦ count P (u*x)*log x/x) atTop (𝓝 (b*u)) := by
  have h₀ : Tendsto (fun x : ℝ ↦ u*x) atTop atTop :=
    tendsto_id.const_mul_atTop hu
  have hl := (tendsto_const_nhds (x := log u)).div_atTop tendsto_log_atTop
  have h : Tendsto (fun x ↦ ratio P (u*x)*u/(log u/log x+1)) atTop (𝓝 (b*u)) := by
    simpa using! (((show Tendsto (ratio P) atTop (𝓝 b) from hd).comp h₀).mul_const u).div
      (hl.add_const 1) (by norm_num)
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1,h₀.eventually (eventually_gt_atTop 1)] with x hx hx'
  have hp := zero_lt_one.trans hx
  have hlog := log_pos hx
  have hlog' := log_pos hx'
  rw [log_mul hu.ne' hp.ne'] at hlog'
  rw [ratio,log_mul hu.ne' hp.ne',div_add_one hlog.ne']
  field_simp

theorem Density.between_lim (hd : Density P b) (hu : 0 < u) (hv : u < v) :
    Tendsto (fun x : ℝ ↦ ((between P (u*x) (v*x)).card:ℝ)*log x/x) atTop
      (𝓝 (b*(v-u))) := by
  rw [mul_sub]
  apply ((hd.fixed (hu.trans hv)).sub (hd.fixed hu)).congr'
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [between_count (mul_le_mul_of_nonneg_right hv.le hx),sub_mul,sub_div]

theorem Density.supply (hd : Density P b) (hb : 0 < b) (hu : 0 < u) (hv : u < v) :
    ∀ᶠ x : ℝ in atTop, b*(v-u)/2 * (x/log x) ≤ (between P (u*x) (v*x)).card := by
  have hh : b*(v-u)/2 < b*(v-u) := half_lt_self (mul_pos hb (sub_pos.mpr hv))
  filter_upwards [eventually_gt_atTop 1,(hd.between_lim hu hv).eventually (lt_mem_nhds hh)]
    with x hx hh'
  rw [← mul_div_assoc,div_le_iff₀ (log_pos hx)]
  exact ((lt_div_iff₀ (zero_lt_one.trans hx)).mp hh').le

theorem Density.exists_prime (hd : Density P b) (hb : 0 < b) (hu : 0 < u) (hv : u < v) :
    ∀ᶠ x : ℝ in atTop, ∃ p ∈ P, u*x < p ∧ (p:ℝ) ≤ v*x := by
  filter_upwards [eventually_gt_atTop 1,hd.supply hb hu hv] with x hx hh
  have hp := zero_lt_one.trans hx
  have ht := hu.trans hv
  have hc : (0:ℝ) < (between P (u*x) (v*x)).card :=
    lt_of_lt_of_le (mul_pos (half_pos (mul_pos hb (sub_pos.mpr hv))) (div_pos hp (log_pos hx))) hh
  obtain ⟨p,hp'⟩ := card_pos.mp (by exact_mod_cast hc)
  obtain ⟨h₁,h₂,h₃⟩ := (mem_between (mul_pos hu hp).le (mul_pos ht hp).le).mp hp'
  exact ⟨p,h₃,h₁,h₂⟩

end
end
end ConductorCutoffs.Primes
