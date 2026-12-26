module

public import ConductorCutoffs.TransitionScale
public import ConductorCutoffs.SignPolynomial

/-! # Explicit uniform bounds below order two -/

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

variable [Nonempty ι]

theorem fixed_lower (ha : a ≠ 0) (hd : 0 < δ) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ y : ℝ in atTop, ∀ {Q p : ℝ} {A : ℕ → Prop} {K : Data → Region → Prop},
      Boundary a δ y Q A K → 1 ≤ p → p ≤ 2 →
      k/y^10 ≤ supremum P y Q p A K Set.univ := by
  obtain ⟨k,hk,h⟩ := Signs.uniform_lower P ha hd 0
  refine ⟨k,hk,?_⟩
  filter_upwards [h,eventually_ge_atTop 1,eventual_bounded P (le_refl (0:ℝ))]
    with y hw hy hb Q p A K H hp hp'
  obtain ⟨J,hJ,hj⟩ := H.moduli
  obtain ⟨s,hs,hs'⟩ := H.data
  have hq := H.window.one hd.le (zero_le_one.trans hy)
  obtain ⟨x,hx,he⟩ := realize P (zero_lt_one.trans_le hq) (zero_lt_one.trans_le hp)
    hj hs' (hw H.window hJ hs hp hp')
  refine he.trans (le_csSup ?_ hx)
  rcases hp'.eq_or_lt with rfl|ht
  · simpa [exponent] using hb hq H.high A K Set.univ
  exact ⟨_,fixed_upper P hy hq H.high hp ht A K Set.univ⟩

/-- The fixed-order part of Theorem 1.2. The same constant and threshold
work simultaneously for every order below two. -/
theorem fixed (ha : a ≠ 0) (hd : 0 < δ) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ y : ℝ in atTop, ∀ {Q p : ℝ} {A : ℕ → Prop} {K : Data → Region → Prop},
      Boundary a δ y Q A K → 1 ≤ p → p < 2 →
      k/y^10 ≤ supremum P y Q p A K Set.univ ∧
      supremum P y Q p A K Set.univ ≤ 7*((2:ℝ)^23*y)^firstLoss p := by
  obtain ⟨k,hk,h⟩ := fixed_lower P ha hd
  refine ⟨k,hk,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with y H hy Q p A K h hp hp'
  exact ⟨H h hp hp'.le,csSup_le ⟨0,Set.mem_insert _ _⟩ (fixed_upper P hy
    (h.window.one hd.le (zero_le_one.trans hy)) h.high hp hp' A K Set.univ)⟩

end
end
end ConductorCutoffs.Transition
