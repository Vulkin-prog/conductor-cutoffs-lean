module

public import ConductorCutoffs.ProfileSharp

/-! # From the open and closed bounds to local and global exponents -/

namespace ConductorCutoffs.Profiles
open MeasureTheory Real Filter
open scoped ENNReal
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open scoped Topology

variable {α ι : Type*} [Fintype ι] {l : Filter α} {b : ι → ℝ} {t : ℝ}

/-- The two inequalities of §2 on the logarithmic scale. A filter
allows the simultaneous limit in V and the permitted choices of Q. -/
structure Bounds (l : Filter α) (R : Profile ι → EReal)
    (F : α → Set (Profile ι) → EReal) : Prop where
  lower : ∀ O, IsOpen O → (⨆ ν ∈ O, R ν) ≤ liminf (fun i ↦ F i O) l
  upper : ∀ K, IsClosed K → limsup (fun i ↦ F i K) l ≤ ⨆ ν ∈ K, R ν

theorem Bounds.global {F : α → Set (Profile ι) → EReal} (H : Bounds l (score b t) F)
    (hb : ∀ j, 0 ≤ b j) (hB : 0 < ∑ j, b j) :
    Tendsto (fun i ↦ F i Set.univ) l (𝓝 (↑(√(∑ j, b j)*phi (t/√(∑ j, b j))) : EReal)) := by
  obtain ⟨⟨ν,hν⟩,hu⟩ := maximum_scaled hb hB t
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · refine le_trans ?_ (H.lower _ isOpen_univ)
    exact le_iSup_of_le ν (le_iSup_of_le (Set.mem_univ ν) hν.ge)
  · refine le_trans (H.upper _ isClosed_univ) ?_
    exact iSup_le fun ξ ↦ iSup_le fun _ ↦ hu (Set.mem_range_self ξ)

theorem Bounds.gap {F : α → Set (Profile ι) → EReal} (H : Bounds l (score b t) F)
    (hb : ∀ j, 0 ≤ b j) (hB : 0 < ∑ j, b j)
    {K : Set (Profile ι)} (hc : IsClosed K)
    (ho : star hb (slope_pos hB t) (slope_add_pos hB t) ∉ K) :
    ∃ r : ℝ, r < √(∑ j, b j)*phi (t/√(∑ j, b j)) ∧ limsup (fun i ↦ F i K) l ≤ r := by
  obtain ⟨r,hr,hf⟩ := strict_gap hb (slope_pos hB t) (slope_add_pos hB t)
    (slope_eq hB t) hc ho
  rw [peak_scale hB] at hr
  exact ⟨r,hr,(H.upper _ hc).trans (iSup_le fun ν ↦ iSup_le fun hν ↦ (hf ν hν).le)⟩

def band (r η : ℝ) := {ν : Profile Unit | |mass ν-r| < η}

theorem band_open (r η : ℝ) : IsOpen (band r η) :=
  isOpen_lt (mass_continuous.sub continuous_const).abs continuous_const

variable {F : α → Set (Profile Unit) → EReal}

theorem Bounds.band_lower (H : Bounds l (entropy single) F) (t : ℝ) {η : ℝ} (hη : 0 < η) :
    ↑(envelope (h t)) ≤ liminf (fun i ↦ F i (band (h t) η)) l := by
  refine le_trans ?_ (H.lower _ (band_open _ _))
  have hm : optimal t ∈ band (h t) η := by
    change |mass (optimal t)-mass (optimal t)| < η
    simpa using hη
  refine le_iSup_of_le (optimal t) (le_iSup_of_le hm ?_)
  rw [entropy,ite_eq_left (optimal_budget t),optimal_entropy,param]

theorem Bounds.band_upper (H : Bounds l (entropy single) F) (hm : ∀ᶠ i in l, Monotone (F i))
    (t η : ℝ) :
    limsup (fun i ↦ F i (band (h t) η)) l ≤ ↑(envelope (h t)+|t| * η) := by
  let K := {ν : Profile Unit | |mass ν-h t| ≤ η}
  have hc : IsClosed K := isClosed_le (mass_continuous.sub continuous_const).abs continuous_const
  have hs : band (h t) η ⊆ K := fun ν hν ↦ (show |mass ν-h t| < η from hν).le
  refine le_trans (limsup_le_limsup (hm.mono fun _ hi ↦ hi hs)) ((H.upper K hc).trans ?_)
  refine iSup_le fun ν ↦ iSup_le fun hν ↦ ?_
  by_cases hi : InBudget ν
  · rw [entropy,ite_eq_left hi,EReal.coe_le_coe_iff,param]
    have hu : t*(mass ν-h t) ≤ |t| * η := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hν (abs_nonneg _)
    linarith [single_bound hi t,single_max t,optimal_entropy t]
  · rw [entropy,ite_eq_right hi]
    exact bot_le

/-- Both iterated limits in Corollary 8.2, conditional here on the
arithmetic bounds for the given family. -/
theorem Bounds.local_mass [l.NeBot] (H : Bounds l (entropy single) F)
    (hm : ∀ᶠ i in l, Monotone (F i)) {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun η ↦ liminf (fun i ↦ F i (band r η)) l) (𝓝[>] 0) (𝓝 (envelope r : EReal)) ∧
    Tendsto (fun η ↦ limsup (fun i ↦ F i (band r η)) l) (𝓝[>] 0) (𝓝 (envelope r : EReal)) := by
  rw [← h_range] at hr
  obtain ⟨t,rfl⟩ := hr
  have hc : Continuous (fun η ↦ (↑(envelope (h t)+|t| * η) : EReal)) :=
    continuous_coe_real_ereal.comp (continuous_const.add (continuous_const.mul continuous_id))
  have hu : Tendsto (fun η ↦ (↑(envelope (h t)+|t| * η) : EReal)) (𝓝[>] 0)
      (𝓝 (envelope (h t) : EReal)) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_
      (Eventually.of_forall fun η ↦ (liminf_le_limsup).trans (H.band_upper hm t η))
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact H.band_lower t hη
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_
      (Eventually.of_forall (H.band_upper hm t))
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (H.band_lower t hη).trans liminf_le_limsup

end
end
end ConductorCutoffs.Profiles
