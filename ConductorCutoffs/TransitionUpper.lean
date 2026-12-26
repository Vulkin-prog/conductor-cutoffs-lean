module

public import ConductorCutoffs.TransitionCover

/-! # Closed-set upper bound of Theorem 2.1 for projections -/

namespace ConductorCutoffs.Transition
open Real Finset Filter FreeNumerator FreeNumerator.Conduct Primes Profiles
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] (P : Classes ι) {y Q t p ε δ R : ℝ} {T : Finset ℕ}
    {z : Data} {u : Region}

open Tilted

theorem tolerance {a : ℝ} (ht : 0 ≤ t) (ha : a < R) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ a+4*t*δ+δ < R-t*δ := by
  let δ := min ((R-a)/(6*(t+1))) (1/2)
  have he : 0 < δ := by unfold δ; positivity
  have hh : δ*(6*(t+1)) ≤ R-a := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  exact ⟨δ,he,(min_le_right _ _).trans_lt (by norm_num),by nlinarith [mul_nonneg he.le ht]⟩

theorem closed_estimate (ht : 0 ≤ t) {F : Set (Profile ι)} (hc : IsClosed F)
    (hR : (⨆ ν ∈ F, score P.b t ν) < R) :
    ∀ᶠ y : ℝ in atTop, ∀ {Q : ℝ}, 1 ≤ Q → Q ≤ (exp y)^3 →
      ∀ {z : Data} {u : Region}, z.Ok (exp y) ((exp y)^2) Q → u.Ok (exp y) ((exp y)^2) Q →
      ∀ A : ℕ → Prop, moment (selected P y Q A F) Q (exponent t y) (boundary (exp y) Q z u) ≤
        exp (R*S y) := by
  obtain ⟨a,ha,ha'⟩ := EReal.exists_between_coe_real hR
  obtain ⟨δ,hd,hd',hb⟩ := tolerance ht (EReal.coe_lt_coe_iff.mp ha')
  have hh : ∀ ν ∈ {ν : Profile ι | InBudget ν 4} ∩ F, score P.b t ν < a := by
    intro ν hν
    exact (show score P.b t ν ≤ ⨆ ξ ∈ F, score P.b t ξ from
      le_iSup_of_le ν (le_iSup_of_le hν.2 le_rfl)).trans_lt ha
  obtain ⟨U,hU⟩ := finite_trials (fun j ↦ (P.pos j).le) ((compact_budget 4).inter_right hc) hh
  filter_upwards [finite_sum P ht hd.le hd a U,absorb U.card hb,Scarcity.empirical P hd hd' hd,
    eventually_gt_atTop 1] with y H hx hg hy Q hq hu z u hz hl A
  have hp := zero_lt_one.trans_le hq
  have hs : selected P y Q A F ⊆ full P Q := filter_subset ..
  have hf : ∀ q ∈ selected P y Q A F, InBudget (emp P y q) 4 :=
    fun _ h ↦ selected_budget hy hp hu h
  have ht' := H hq hu hz hl hs hf fun q h ↦ hU _ ⟨hf q h,(mem_selected.mp h).2.2⟩
  have hv := (sum_le_sum_of_subset_of_nonneg hs (f := fun q ↦
    exp ((1-δ)*y*mass (emp P y q))) (fun _ _ _ ↦ (exp_pos _).le)).trans (hg hp hu)
  rw [mul_left_comm] at ht'
  have ht'' := ht'.trans (mul_le_mul_of_nonneg_left hx hp.le)
  simpa only [sub_add_cancel] using interpolate hy ht hp
    (fun q _ ↦ boundary_nn (exp_pos y).le hp.le z u q) ht'' hv

/-- K can impose any additional requirements on the data. A restricts the moduli. -/
def values (y Q p : ℝ) (A : ℕ → Prop) (K : Data → Region → Prop) (F : Set (Profile ι)) :=
  insert 0 {x : ℝ | ∃ (z : Data) (u : Region), z.Ok (exp y) ((exp y)^2) Q ∧ u.Ok (exp y) ((exp y)^2) Q ∧ K z u ∧
    x = moment (selected P y Q A F) Q p (boundary (exp y) Q z u)}

def supremum (y Q p : ℝ) (A : ℕ → Prop) (K : Data → Region → Prop) (F : Set (Profile ι)) :=
  sSup (values P y Q p A K F)

def rate (y Q t : ℝ) (A : ℕ → Prop) (K : Data → Region → Prop) (F : Set (Profile ι)) :=
  logRate y (supremum P y Q (exponent t y) A K F)

theorem values_upper (ht : 0 ≤ t) {F : Set (Profile ι)} (hc : IsClosed F)
    (hR : (⨆ ν ∈ F, score P.b t ν) < R) :
    ∀ᶠ y : ℝ in atTop, ∀ {Q : ℝ}, 1 ≤ Q → Q ≤ (exp y)^3 →
      ∀ (A : ℕ → Prop) (K : Data → Region → Prop),
        exp (R*S y) ∈ upperBounds (values P y Q (exponent t y) A K F) := by
  filter_upwards [closed_estimate P ht hc hR] with y h Q hq hu A K
  rintro x (rfl|⟨z,u,hz,hl,_,rfl⟩)
  · exact (exp_pos _).le
  exact h hq hu hz hl A

/-- Equation (upper-set) uniformly in Q. The class and the supplementary
restriction on moduli can both depend on the index. -/
theorem closed_upper {α : Type*} {l : Filter α} {Y Q : α → ℝ} (hy : Tendsto Y l atTop)
    (hq : ∀ᶠ i in l, 1 ≤ Q i ∧ Q i ≤ (exp (Y i))^3) (ht : 0 ≤ t)
    (A : α → ℕ → Prop) (K : α → Data → Region → Prop)
    {F : Set (Profile ι)} (hc : IsClosed F) :
    limsup (fun i ↦ rate P (Y i) (Q i) t (A i) (K i) F) l ≤ ⨆ ν ∈ F, score P.b t ν := by
  refine rate_upper hy (fun R hR ↦ ?_)
  filter_upwards [hy.eventually (values_upper P ht hc hR),hq] with i hi h
  exact csSup_le ⟨0,Set.mem_insert _ _⟩ (hi h.1 h.2 _ _)

end
end
end ConductorCutoffs.Transition
