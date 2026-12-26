module

public import ConductorCutoffs.TransitionDomain

/-! # The projection half of the profile theorem and the near-two law -/

namespace ConductorCutoffs.Transition
open Real Finset Filter FreeNumerator FreeNumerator.Conduct Primes Profiles
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] (P : Classes ι) {y Q t p ε δ R : ℝ} {T : Finset ℕ}
    {z : Data} {u : Region}
variable {a : ℤ} {A J : ℕ → Prop} {K : Data → Region → Prop} {s : Finset ℕ}
    {O : Set (Profile ι)} {ν : Profile ι}
open Tilted

variable {α : Type*} {l : Filter α} {Y Q' : α → ℝ}
  {A' : α → ℕ → Prop} {K' : α → Data → Region → Prop}

theorem in_range (hy : Tendsto Y l atTop) (hd : 0 ≤ δ)
    (hw : ∀ᶠ i in l, Boundary a δ (Y i) (Q' i) (A' i) (K' i)) :
    ∀ᶠ i in l, 1 ≤ Q' i ∧ Q' i ≤ (exp (Y i))^3 := by
  filter_upwards [hw,hy.eventually (eventually_ge_atTop 0)] with i h hi
  exact ⟨h.window.one hd hi,h.high⟩

variable [Nonempty ι]

theorem open_lower (hy : Tendsto Y l atTop) (ha : a ≠ 0) (hd : 0 < δ)
    (hw : ∀ᶠ i in l, Boundary a δ (Y i) (Q' i) (A' i) (K' i))
    (ht : 0 ≤ t) (ho : IsOpen O) :
    (⨆ ν ∈ O, score P.b t ν) ≤ liminf (fun i ↦ rate P (Y i) (Q' i) t (A' i) (K' i) O) l := by
  refine iSup_le fun ν ↦ iSup_le fun hν ↦ ?_
  by_cases hi : InBudget ν
  · rw [score,ite_eq_left hi]
    refine rate_lower hy (fun r hr ↦ ?_)
    filter_upwards [hw,in_range hy hd.le hw,hy.eventually (eventual_bounded P ht),
      hy.eventually (Signs.order_range ht),
      hy.eventually (Signs.open_estimate P ha ht hd hi ho hν (EReal.coe_lt_coe_iff.mp hr) 0)]
      with i h hi' hb hp hh
    obtain ⟨J,hJ,hj⟩ := h.moduli
    obtain ⟨s,hs,hs'⟩ := h.data
    obtain ⟨x,hx,hx'⟩ := realize P (zero_lt_one.trans_le hi'.1) (zero_lt_one.trans_le hp.1)
      hj hs' (hh h.window hJ hs)
    exact hx'.trans (le_csSup (hb hi'.1 hi'.2 _ _ _) hx)
  rw [score,ite_eq_right hi]
  exact bot_le

/-- Theorem 2.1, projection moments. Both the domain and the moduli can
vary along the limiting filter, subject to the stated class inclusions. -/
theorem variational (hy : Tendsto Y l atTop) (ha : a ≠ 0) (hd : 0 < δ)
    (hw : ∀ᶠ i in l, Boundary a δ (Y i) (Q' i) (A' i) (K' i)) (ht : 0 ≤ t) :
    Bounds l (score P.b t) (fun i ↦ rate P (Y i) (Q' i) t (A' i) (K' i)) :=
  ⟨fun _ h ↦ open_lower P hy ha hd hw ht h,
    fun _ h ↦ closed_upper P hy (in_range hy hd.le hw) ht A' K' h⟩

theorem global (hy : Tendsto Y l atTop) (ha : a ≠ 0) (hd : 0 < δ)
    (hw : ∀ᶠ i in l, Boundary a δ (Y i) (Q' i) (A' i) (K' i)) (ht : 0 ≤ t) :
    Tendsto (fun i ↦ rate P (Y i) (Q' i) t (A' i) (K' i) Set.univ) l
      (𝓝 (↑(√(∑ j, P.b j)*phi (t/√(∑ j, P.b j))) : EReal)) :=
  (variational P hy ha hd hw ht).global (fun j ↦ (P.pos j).le)
    (sum_pos (fun j _ ↦ P.pos j) univ_nonempty)

/- Theorem 1.2, equation (near-two). -/
omit [Fintype ι] [Nonempty ι] in
theorem near_two (hy : Tendsto Y l atTop) (ha : a ≠ 0) (hd : 0 < δ)
    (hw : ∀ᶠ i in l, Boundary a δ (Y i) (Q' i) (A' i) (K' i)) (ht : 0 ≤ t) :
    Tendsto (fun i ↦ rate Primes.all (Y i) (Q' i) t (A' i) (K' i) Set.univ) l
      (𝓝 (phi t : EReal)) := by
  simpa [Primes.all] using global Primes.all hy ha hd hw ht

/- Corollary 8.2, with both inner limits. -/
omit [Fintype ι] [Nonempty ι] in
theorem local_mass [l.NeBot] (hy : Tendsto Y l atTop) (ha : a ≠ 0) (hd : 0 < δ)
    (hw : ∀ᶠ i in l, Boundary a δ (Y i) (Q' i) (A' i) (K' i))
    {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun η ↦ liminf (fun i ↦ rate Primes.all (Y i) (Q' i) 0 (A' i) (K' i) (band r η)) l)
      (𝓝[>] 0) (𝓝 (envelope r : EReal)) ∧
    Tendsto (fun η ↦ limsup (fun i ↦ rate Primes.all (Y i) (Q' i) 0 (A' i) (K' i) (band r η)) l)
      (𝓝[>] 0) (𝓝 (envelope r : EReal)) := by
  have he : entropy single = score Primes.all.b 0 := by
    funext ξ
    simp [score,entropy]
    rfl
  have h := variational Primes.all hy ha hd hw (le_refl (0:ℝ))
  rw [← he] at h
  refine h.local_mass ?_ hr
  filter_upwards [hy.eventually (rate_mono Primes.all (le_refl (0:ℝ))),in_range hy hd.le hw]
    with i H hq
  exact H hq.1 hq.2 _ _

end
end
end ConductorCutoffs.Transition
