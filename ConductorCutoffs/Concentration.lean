module

public import ConductorCutoffs.ProfileLimits
public import ConductorCutoffs.GramUpper

/-! # Exponential concentration from a strict gap on closed sets -/

namespace ConductorCutoffs.Concentration
open Real Finset Filter Primes Profiles
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι α : Type*} {l : Filter α} {Y X W F G : α → ℝ} {ν : Profile ι}
    {K : Set (Profile ι)} {m : α → Set (Profile ι) → ℝ}
    {r t y c U V p a : ℝ} {b : ι → ℝ}

def Sharp (l : Filter α) (Y W : α → ℝ) (r : ℝ) :=
  Tendsto (fun i ↦ logRate (Y i) (W i)) l (𝓝 (r:EReal))

def Small (l : Filter α) (Y F : α → ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, F i ≤ exp (-c*S (Y i))

/-- The probability of a set is its weight divided by the total weight. -/
structure Concentrated (l : Filter α) (Y : α → ℝ)
    (m : α → Set (Profile ι) → ℝ) (ν : Profile ι) : Prop where
  positive : ∀ᶠ i in l, 0 < m i Set.univ
  rare : ∀ K, IsClosed K → ν ∉ K →
    Small l Y (fun i ↦ m i K / m i Set.univ)

theorem Sharp.below (h : Sharp l Y W r) (hy : Tendsto Y l atTop) (ha : a < r) :
    ∀ᶠ i in l, exp (a*S (Y i)) ≤ W i := by
  filter_upwards [hy.eventually (eventually_gt_atTop 1),
    h.eventually (lt_mem_nhds (EReal.coe_lt_coe_iff.mpr ha))] with i hi he
  exact (le_logRate hi).mp he.le

theorem Sharp.pos (h : Sharp l Y W r) (hy : Tendsto Y l atTop) : ∀ᶠ i in l, 0 < W i :=
  (h.below hy (sub_one_lt r)).mono fun _ hh ↦ (exp_pos _).trans_le hh

theorem Small.squeeze (h : Small l Y F) (hy : Tendsto Y l atTop)
    (hn : ∀ᶠ i in l, 0 ≤ F i) : Tendsto F l (𝓝 0) := by
  obtain ⟨c,hc,he⟩ := h
  have hh := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((S_top.comp hy).const_mul_atTop hc))
  simp only [Function.comp_def,← neg_mul] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh hn he

theorem Small.mono (h : Small l Y F) (hh : ∀ᶠ i in l, G i ≤ F i) : Small l Y G := by
  obtain ⟨c,hc,he⟩ := h
  exact ⟨c,hc,(hh.and he).mono fun _ h ↦ h.1.trans h.2⟩

theorem Sharp.ratio (h : Sharp l Y W r) (hy : Tendsto Y l atTop)
    (hu : limsup (fun i ↦ logRate (Y i) (X i)) l < r) :
    Small l Y (fun i ↦ X i / W i) := by
  obtain ⟨a,hu',ha⟩ := EReal.exists_between_coe_real hu
  obtain ⟨d,h₁,h₂⟩ := exists_between (EReal.coe_lt_coe_iff.mp ha)
  refine ⟨d-a,sub_pos.mpr h₁,?_⟩
  filter_upwards [hy.eventually (eventually_gt_atTop 1),eventually_lt_of_limsup_lt hu',
    h.below hy h₂] with i hi h₃ h₄
  have hp := (exp_pos _).trans_le h₄
  rw [div_le_iff₀ hp]
  exact ((logRate_le hi).mp h₃.le).trans ((le_of_eq (by rw [← exp_add]; ring_nf)).trans
    (mul_le_mul_of_nonneg_left h₄ (exp_pos _).le))

theorem Small.power (h : Small l Y F) (hy : Tendsto Y l atTop)
    (hn : ∀ᶠ i in l, 0 ≤ F i) (hp : ∀ᶠ i in l, 1/2 ≤ W i) :
    Small l Y (fun i ↦ (F i)^(W i)) := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [hy.eventually (eventually_gt_atTop 1),he,hn,hp] with i hi hu hv hw
  refine (rpow_le_rpow hv hu (by linarith : 0 ≤ W i)).trans ?_
  rw [← exp_mul,exp_le_exp]
  have hh := mul_le_mul_of_nonneg_left hw (mul_nonneg hc.le (S_pos hi).le)
  linarith

variable [Fintype ι] [Nonempty ι]

theorem total_pos (P : Classes ι) : 0 < ∑ j, P.b j :=
  sum_pos (fun j _ ↦ P.pos j) univ_nonempty

def optimum (P : Classes ι) (t : ℝ) :=
  star (fun j ↦ (P.pos j).le) (slope_pos (total_pos P) t) (slope_add_pos (total_pos P) t)

def value (P : Classes ι) (t : ℝ) := √(∑ j, P.b j)*phi (t/√(∑ j, P.b j))

theorem away (P : Classes ι) (hc : IsClosed K) (ho : optimum P t ∉ K) :
    (⨆ μ ∈ K, score P.b t μ) < value P t := by
  have hb := total_pos P
  obtain ⟨r,hr,hf⟩ := strict_gap (fun j ↦ (P.pos j).le) (slope_pos hb t)
    (slope_add_pos hb t) (slope_eq hb t) hc ho
  rw [peak_scale hb] at hr
  exact lt_of_le_of_lt (iSup_le fun μ ↦ iSup_le fun hμ ↦ (hf μ hμ).le)
    (EReal.coe_lt_coe_iff.mpr hr)

omit [Nonempty ι] in
theorem value_zero (P : Classes ι) : value P 0 = 2*√(∑ j, P.b j) := by
  rw [value,zero_div,phi_zero,mul_comm]

end
end
end ConductorCutoffs.Concentration
