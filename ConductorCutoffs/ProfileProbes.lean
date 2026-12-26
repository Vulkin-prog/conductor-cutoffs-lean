module

public import ConductorCutoffs.TransitionConsequences

/-! # A finite collection of normalized tests inside any open neighborhood -/

namespace ConductorCutoffs.Cells
open Real Finset Filter MeasureTheory Primes Profiles
open scoped ENNReal NNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} {P : Classes ι} {ν ξ : Profile ι} {y B ε δ η α θ : ℝ} {m n p : ℕ}

structure Probe (ι : Type*) where
  j : ι
  f : BoundedContinuousFunction Ray ℝ
  bound : ∀ x, |f x| ≤ 1

def Probe.eval (c : Probe ι) (ν : Profile ι) :=
  ∫ x, c.f x ∂(ν c.j : Measure Ray)

def Probe.normalize (j : ι) (f : BoundedContinuousFunction Ray ℝ) : Probe ι where
  j := j
  f := (‖f‖+1)⁻¹ • f
  bound x := by
    change |(‖f‖+1)⁻¹ * f x| ≤ 1
    rw [abs_mul,abs_of_pos (by positivity),← Real.norm_eq_abs,inv_mul_le_iff₀ (by positivity)]
    linarith [f.norm_coe_le_norm x]

theorem Probe.cont (c : Probe ι) : Continuous c.eval :=
  (FiniteMeasure.continuous_integral c.f).comp (continuous_apply c.j)

theorem Probe.ext (h : ∀ c : Probe ι, c.eval ν = c.eval ξ) : ν = ξ := by
  funext j
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  have he := h (normalize j f)
  change (∫ x, (‖f‖+1)⁻¹ * f x ∂(ν j : Measure Ray)) =
    ∫ x, (‖f‖+1)⁻¹ * f x ∂(ξ j : Measure Ray) at he
  rw [integral_const_mul,integral_const_mul] at he
  exact mul_left_cancel₀ (by positivity : (‖f‖+1)⁻¹ ≠ 0) he

theorem Probe.abs_eval (c : Probe ι) (ν : Profile ι) :
    |c.eval ν| ≤ (ν c.j : Measure Ray).real Set.univ := by
  rw [Probe.eval,← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const
    (ae_of_all _ (fun x ↦ show ‖c.f x‖ ≤ 1 by rw [Real.norm_eq_abs]; exact c.bound x))).trans_eq
      (one_mul _)

variable [Fintype ι]

theorem Probe.le_mass (c : Probe ι) (ν : Profile ι) : |c.eval ν| ≤ mass ν :=
  (c.abs_eval ν).trans (single_le_sum
    (f := fun j ↦ (ν j : Measure Ray).real Set.univ)
    (fun _ _ ↦ measureReal_nonneg) (mem_univ c.j))

theorem neighborhood {O : Set (Profile ι)} (ho : IsOpen O) (hν : ν ∈ O) (M : ℝ) :
    ∃ (T : Finset (Probe ι)) (ε : ℝ), 0 < ε ∧
      ∀ ξ : Profile ι, InBudget ξ M → (∀ c ∈ T, |c.eval ξ-c.eval ν| ≤ ε) → ξ ∈ O := by
  let J := Probe ι × Set.Ioi (0:ℝ)
  let U (a : J) := {ξ : Profile ι | (a.2:ℝ) < |a.1.eval ξ-a.1.eval ν|}
  have hu : ∀ a, IsOpen (U a) :=
    fun a ↦ isOpen_lt continuous_const (a.1.cont.sub continuous_const).abs
  have hc := (compact_budget (ι := ι) M).inter_right ho.isClosed_compl
  have hh : {ξ | InBudget ξ M} ∩ Oᶜ ⊆ ⋃ a, U a := by
    intro ξ h
    have hn : ξ ≠ ν := fun e ↦ h.2 (e.symm ▸ hν)
    obtain ⟨c,he⟩ := not_forall.mp (mt Probe.ext hn)
    have hp := abs_pos.mpr (sub_ne_zero.mpr he)
    exact Set.mem_iUnion.mpr ⟨(c,⟨|c.eval ξ-c.eval ν|/2,half_pos hp⟩),half_lt_self hp⟩
  obtain ⟨T,ht⟩ := hc.elim_finite_subcover U hu hh
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ∈ T, r < (a.2:ℝ) :=
    (eventually_all_finset T).mpr (fun a _ ↦ (gt_mem_nhds a.2.property).filter_mono nhdsWithin_le_nhds)
  obtain ⟨ε,he,hε⟩ := (hpos.and self_mem_nhdsWithin).exists
  refine ⟨T.image Prod.fst,ε,hε,fun ξ hb h ↦ ?_⟩
  by_contra hn
  obtain ⟨a,ha,hh⟩ := Set.mem_iUnion₂.mp (ht ⟨hb,hn⟩)
  exact (he a ha).not_ge (le_trans (le_of_lt hh) (h a.1 (mem_image_of_mem _ ha)))

end
end
end ConductorCutoffs.Cells
