module

public import ConductorCutoffs.TransitionUpper
public import ConductorCutoffs.ProfileLimits
public import ConductorCutoffs.GramUpper

/-! # Uniform boundedness, monotonicity and the upper half of the transition law -/

namespace ConductorCutoffs.Transition
open Real Finset Filter FreeNumerator FreeNumerator.Conduct Primes Profiles
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] (P : Classes ι) {y Q t p ε δ R : ℝ} {T : Finset ℕ}
    {z : Data} {u : Region}

open Tilted

theorem moment_mono {T U : Finset ℕ} {Z : ℕ → ℝ} (hT : T ⊆ U) (hz : ∀ i, 0 ≤ Z i)
    (hq : 0 ≤ Q) (hp : 0 < p) : moment T Q p Z ≤ moment U Q p Z :=
  rpow_le_rpow (div_nonneg (sum_nonneg fun i _ ↦ rpow_nonneg (hz i) _) hq)
    (div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hT
      (fun i _ _ ↦ rpow_nonneg (hz i) _)) hq) (by positivity)

omit [Fintype ι] in
theorem data_mono (hq : 0 ≤ Q) (hp : 0 < p) (z : Data) (u : Region)
    {A : ℕ → Prop} {F G : Set (Profile ι)} (h : F ⊆ G) (y : ℝ) :
    moment (selected P y Q A F) Q p (boundary (exp y) Q z u) ≤
      moment (selected P y Q A G) Q p (boundary (exp y) Q z u) := by
  apply moment_mono _ (boundary_nn (exp_pos y).le hq _ _) hq hp
  intro d hd
  obtain ⟨hl,ha,hf⟩ := mem_selected.mp hd
  exact mem_selected.mpr ⟨hl,ha,h hf⟩

theorem eventual_bounded (ht : 0 ≤ t) :
    ∀ᶠ y : ℝ in atTop, ∀ {Q : ℝ}, 1 ≤ Q → Q ≤ (exp y)^3 →
      ∀ A K F, BddAbove (values P y Q (exponent t y) A K F) := by
  let R := peak (∑ j, P.b j) 1 t
  have hh : (⨆ ν ∈ Set.univ, score P.b t ν) < ↑(R+1) :=
    lt_of_le_of_lt (iSup_le fun ν ↦ iSup_le fun _ ↦
      score_le (fun j ↦ (P.pos j).le) one_pos (by linarith : 0 < 1+t) ν)
      (EReal.coe_lt_coe_iff.mpr (lt_add_one R))
  filter_upwards [closed_estimate P ht isClosed_univ hh,eventually_gt_atTop 1]
    with y h hy Q hq hu A K F
  have hq' := zero_le_one.trans hq
  have hp := r_pos hy ht
  refine ⟨exp ((R+1)*S y),?_⟩
  rintro a (rfl|⟨z,u,hz,hl,_,rfl⟩)
  · exact (exp_pos _).le
  exact (data_mono P hq' (by rw [exponent_eq]; positivity) z u (Set.subset_univ F) y).trans
    (h hq hu hz hl A)

theorem rate_mono (ht : 0 ≤ t) :
    ∀ᶠ y : ℝ in atTop, ∀ {Q : ℝ}, 1 ≤ Q → Q ≤ (exp y)^3 → ∀ A K,
      Monotone (rate P y Q t A K) := by
  filter_upwards [eventual_bounded P ht,eventually_gt_atTop 1] with y H hy Q hq hu A K F G h
  have hp := r_pos hy ht
  refine Primes.rate_mono hy (csSup_le ⟨0,Set.mem_insert _ _⟩ ?_)
  rintro a (rfl|⟨z,u,hz,hl,hk,rfl⟩)
  · exact le_csSup (H hq hu A K G) (Set.mem_insert _ _)
  exact (data_mono P (zero_le_one.trans hq) (by rw [exponent_eq]; positivity) z u h y).trans
    (le_csSup (H hq hu A K G) (Or.inr ⟨z,u,hz,hl,hk,rfl⟩))

variable {α : Type*} {l : Filter α} {Y Q' : α → ℝ}

theorem upper [Nonempty ι] (hy : Tendsto Y l atTop)
    (hq : ∀ᶠ i in l, 1 ≤ Q' i ∧ Q' i ≤ (exp (Y i))^3) (ht : 0 ≤ t)
    (A : α → ℕ → Prop) (K : α → Data → Region → Prop) :
    limsup (fun i ↦ rate P (Y i) (Q' i) t (A i) (K i) Set.univ) l ≤
      ↑(√(∑ j, P.b j) * phi (t/√(∑ j, P.b j))) := by
  have hb : 0 < ∑ j, P.b j := sum_pos (fun j _ ↦ P.pos j) univ_nonempty
  have h := maximum_scaled (fun j ↦ (P.pos j).le) hb t
  exact (closed_upper P hy hq ht A K isClosed_univ).trans
    (iSup_le fun ν ↦ iSup_le fun _ ↦ h.2 (Set.mem_range_self ν))

theorem near_two_upper (hy : Tendsto Y l atTop)
    (hq : ∀ᶠ i in l, 1 ≤ Q' i ∧ Q' i ≤ (exp (Y i))^3) (ht : 0 ≤ t)
    (A : α → ℕ → Prop) (K : α → Data → Region → Prop) :
    limsup (fun i ↦ rate Primes.all (Y i) (Q' i) t (A i) (K i) Set.univ) l ≤ ↑(phi t) := by
  simpa [Primes.all] using upper Primes.all hy hq ht A K

end
end
end ConductorCutoffs.Transition
