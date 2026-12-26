module

public import ConductorCutoffs.CutReadout
public import ConductorCutoffs.CutIntegrals

/-! # From profile concentration to simultaneous counts and logarithmic weights -/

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
variable {P : Classes ι} {j : ι} {d p₀ : ℕ}
variable {I : α → Finset ℕ} {w : α → ℕ → ℝ} {D₀ : ℕ → ℝ} {Z : α → ℕ → ℝ}
  {ε : ℝ} {F₀ : Profile ι → ℝ}

def sampled (P : Classes ι) (y : ℝ) (s : Finset ℕ) (w : ℕ → ℝ) (K : Set (Profile ι)) :=
  ∑ d ∈ s with emp P y d ∈ K, w d

theorem sampled_univ (P : Classes ι) (y : ℝ) (s : Finset ℕ) (w : ℕ → ℝ) :
    sampled P y s w Set.univ = ∑ d ∈ s, w d := by simp [sampled]

def outside (s : Finset ℕ) (w Z : ℕ → ℝ) (a ε : ℝ) :=
  (∑ d ∈ s with ε ≤ |Z d - a|, w d) / (∑ d ∈ s, w d)

def InProbability (l : Filter α) (Y : α → ℝ) (I : α → Finset ℕ) (w Z : α → ℕ → ℝ) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → Small l Y (fun i ↦ outside (I i) (w i) (Z i) a ε) ∧
    Tendsto (fun i ↦ outside (I i) (w i) (Z i) a ε) l (𝓝 0)

structure Sampled (l : Filter α) (P : Classes ι) (Y : α → ℝ) (I : α → Finset ℕ)
    (w : α → ℕ → ℝ) (ν : Profile ι) : Prop where
  nn : ∀ᶠ i in l, ∀ d ∈ I i, 0 ≤ w i d
  law : Concentrated l Y (fun i ↦ sampled P (Y i) (I i) (w i)) ν

theorem outside_le {s : Finset ℕ} {w Z : ℕ → ℝ} (hw : ∀ d ∈ s, 0 ≤ w d)
    (hh : ∀ d ∈ s, ε ≤ |Z d - a| → emp P y d ∈ K) :
    outside s w Z a ε ≤ sampled P y s w K / sampled P y s w Set.univ := by
  rw [outside,sampled_univ,sampled]
  refine div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg ?_
    (fun d hd _ ↦ hw d (mem_filter.mp hd).1)) (sum_nonneg hw)
  intro d hd
  obtain ⟨hu,hv⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hu,hh d hu hv⟩

theorem Sampled.stat (h : Sampled l P Y I w ν) (hy : Tendsto Y l atTop)
    (hf : ContinuousAt F₀ ν) (ha : F₀ ν = a)
    (he : ∀ᶠ i in l, ∀ d ∈ I i, F₀ (emp P (Y i) d) = Z i d) :
    InProbability l Y I w Z a := by
  intro ε hε
  have hh : {μ | |F₀ μ - a| < ε} ∈ 𝓝 ν :=
    hf (by simpa [Metric.mem_ball,Real.dist_eq,ha] using Metric.ball_mem_nhds (F₀ ν) hε)
  obtain ⟨O,hO,hopen,hν⟩ := mem_nhds_iff.mp hh
  have ht := h.law.rare Oᶜ hopen.isClosed_compl (by simpa)
  have hs : Small l Y (fun i ↦ outside (I i) (w i) (Z i) a ε) := by
    refine ht.mono ?_
    filter_upwards [h.nn,he] with i hw hz
    refine outside_le hw fun d hu hv h₀ ↦ hv.not_gt ?_
    rw [← hz d hu]
    exact hO h₀
  refine ⟨hs,hs.squeeze hy ?_⟩
  filter_upwards [h.nn] with i hw
  exact div_nonneg (sum_nonneg fun d hd ↦ hw d (mem_filter.mp hd).1) (sum_nonneg hw)

variable [Fintype ι] [Nonempty ι]

theorem distribution (h : Sampled l P Y I w (optimum P 0)) (hy : Tendsto Y l atTop)
    (hB : 1 ≤ B) (j : ι) :
    InProbability l Y I w (fun i ↦ count P j B (Y i)) (share P j * ((1-1/B^2)/2)) ∧
    InProbability l Y I w (fun i ↦ logged P j B (Y i)) (share P j * (1-1/B)) := by
  have hh := optimum_ae P 0 j hB
  have he := hy.eventually (eventually_gt_atTop 1)
  constructor
  · have hc := continuous_statistic j continuous_const (fun _ ↦ (zero_le_one : (0:ℝ) ≤ 1))
      (integrable_const 1) hh
    exact h.stat hy hc (optimal_count P j hB) (he.mono fun _ h _ _ ↦ count_emp P h B j _)
  have hc := continuous_statistic j u_cont (fun x ↦ (u_pos x).le) (optimum_int P 0 j) hh
  exact h.stat hy hc (optimal_logged P j hB) (he.mono fun _ h _ _ ↦ logged_emp P h B j _)

end
end
end ConductorCutoffs.Concentration
