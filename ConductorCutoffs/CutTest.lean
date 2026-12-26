module

public import ConductorCutoffs.Concentration
public import ConductorCutoffs.ProfileMoment

/-! # Two compact continuous approximations to a closed interval -/

namespace ConductorCutoffs.Concentration
open Real Finset Filter Primes Profiles
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι α : Type*} {l : Filter α} {Y X W F G : α → ℝ} {ν : Profile ι}
    {K : Set (Profile ι)} {m : α → Set (Profile ι) → ℝ}
    {r t y c U V p a : ℝ} {b : ι → ℝ}
open MeasureTheory
open scoped ENNReal
variable {B D : ℝ} {μ : Measure Ray} {f : Ray → ℝ} {n : ℕ} {x : Ray}

def partialSum (B : ℝ) (f : Ray → ℝ) (x : Ray) := if u x ≤ B then f x else 0

def test (B a : ℝ) (n : ℕ) (f : Ray → ℝ) (x : Ray) :=
  f x * min 1 (max 0 (a + ((n:ℝ)+1)*(B-u x)))

theorem test_cont (B a : ℝ) (n : ℕ) (hc : Continuous f) : Continuous (test B a n f) :=
  hc.mul (continuous_const.min (continuous_const.max (continuous_const.add
    (continuous_const.mul (continuous_const.sub u_cont)))))

theorem test_compact (ha : a ≤ 1) (B : ℝ) (n : ℕ) (f : Ray → ℝ) :
    HasCompactSupport (test B a n f) := by
  refine HasCompactSupport.intro (compact_preimage (B := B+1)) fun x hx ↦ ?_
  have h : B+1 < u x := lt_of_not_ge hx
  have he : a+((n:ℝ)+1)*(B-u x) ≤ 0 := by nlinarith [(Nat.cast_nonneg (α := ℝ) n)]
  simp [test,max_eq_left he]

theorem test_int [IsFiniteMeasure μ] (ha : a ≤ 1) (B : ℝ) (n : ℕ) (hc : Continuous f) :
    Integrable (test B a n f) μ :=
  (test_cont B a n hc).integrable_of_hasCompactSupport (test_compact ha ..)

theorem sandwich (hf : 0 ≤ f x) (B : ℝ) (n : ℕ) :
    test B 0 n f x ≤ partialSum B f x ∧ partialSum B f x ≤ test B 1 n f x := by
  by_cases hx : u x ≤ B
  · have he := mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) (sub_nonneg.mpr hx)
    have hh : 1 ≤ max 0 (1 + ((n:ℝ)+1)*(B-u x)) := le_max_of_le_right (by linarith)
    rw [partialSum,ite_eq_left hx,test,test,min_eq_left hh,mul_one]
    exact ⟨mul_le_of_le_one_right hf (min_le_left ..),le_rfl⟩
  have he := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (n:ℝ)+1 by positivity)
    (sub_nonpos.mpr (le_of_not_ge hx))
  rw [partialSum,ite_eq_right hx,test,test,zero_add,max_eq_left he,min_eq_right zero_le_one,
    mul_zero]
  exact ⟨le_rfl,mul_nonneg hf (le_min zero_le_one (le_max_left ..))⟩

theorem partial_nn (hf : ∀ x, 0 ≤ f x) (B : ℝ) (x : Ray) : 0 ≤ partialSum B f x := by
  unfold partialSum
  split
  · exact hf x
  exact le_rfl

theorem partial_int [IsFiniteMeasure μ] (hc : Continuous f) (hf : ∀ x, 0 ≤ f x) (B : ℝ) :
    Integrable (partialSum B f) μ := by
  have he : Measurable (partialSum B f) :=
    hc.measurable.ite (measurableSet_le u_meas measurable_const) measurable_const
  refine (test_int le_rfl B 0 hc).mono' he.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (partial_nn hf B x)]
  exact (sandwich (hf x) B 0).2

theorem test_eventually (ha : 0 ≤ a) (ha' : a ≤ 1) (hx : u x ≠ B) (f : Ray → ℝ) :
    ∀ᶠ n : ℕ in atTop, test B a n f x = partialSum B f x := by
  rcases hx.lt_or_gt with h|h
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1/(B-u x)))] with n hn
    have hu := (div_le_iff₀ (sub_pos.mpr h)).mp hn
    have hh : 1 ≤ max 0 (a + ((n:ℝ)+1)*(B-u x)) := le_max_of_le_right (by linarith)
    simp [test,partialSum,h.le,min_eq_left hh]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1/(u x-B)))] with n hn
  have hu := (div_le_iff₀ (sub_pos.mpr h)).mp hn
  have hh : a + ((n:ℝ)+1)*(B-u x) ≤ 0 := by linarith
  simp [test,partialSum,not_le.mpr h,max_eq_left hh]

theorem test_limit (ha : 0 ≤ a) (ha' : a ≤ 1) (hc : Continuous f) (hf : ∀ x, 0 ≤ f x)
    (hi : Integrable f μ) (hb : ∀ᵐ x ∂μ, u x ≠ B) :
    Tendsto (fun n ↦ ∫ x, test B a n f x ∂μ) atTop (𝓝 (∫ x, partialSum B f x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence f
    (fun n ↦ (test_cont B a n hc).measurable.aestronglyMeasurable)
    hi (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
  · rw [test,Real.norm_of_nonneg (mul_nonneg (hf x) (le_min zero_le_one (le_max_left ..)))]
    exact mul_le_of_le_one_right (hf x) (min_le_left ..)
  filter_upwards [hb] with x hx
  exact EventuallyEq.tendsto (test_eventually ha ha' hx f)

def statistic (B : ℝ) (f : Ray → ℝ) (j : ι) (ν : Profile ι) :=
  ∫ x, partialSum B f x ∂(ν j : Measure Ray)

theorem continuous_statistic (j : ι) (hc : Continuous f) (hf : ∀ x, 0 ≤ f x)
    (hi : Integrable f (ν j : Measure Ray)) (hb : ∀ᵐ x ∂(ν j : Measure Ray), u x ≠ B) :
    ContinuousAt (statistic B f j) ν := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨n,hn⟩ := ((test_limit le_rfl zero_le_one hc hf hi hb).eventually (lt_mem_nhds ha)).exists
    have hu := (compact_test (test_cont B 0 n hc) (test_compact zero_le_one ..)).comp
      (continuous_apply (A := fun _ : ι ↦ FiniteMeasure Ray) j)
    filter_upwards [hu.continuousAt.eventually (lt_mem_nhds hn)] with μ hμ
    exact hμ.trans_le (integral_mono (test_int zero_le_one B n hc)
      (partial_int hc hf B) fun x ↦ (sandwich (hf x) B n).1)
  intro a ha
  obtain ⟨n,hn⟩ := ((test_limit zero_le_one le_rfl hc hf hi hb).eventually (gt_mem_nhds ha)).exists
  have hu := (compact_test (test_cont B 1 n hc) (test_compact le_rfl ..)).comp
    (continuous_apply (A := fun _ : ι ↦ FiniteMeasure Ray) j)
  filter_upwards [hu.continuousAt.eventually (gt_mem_nhds hn)] with μ hμ
  exact lt_of_le_of_lt (integral_mono (partial_int hc hf B)
    (test_int le_rfl B n hc) fun x ↦ (sandwich (hf x) B n).2) hμ

end
end
end ConductorCutoffs.Concentration
