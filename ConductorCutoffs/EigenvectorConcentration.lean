module

public import ConductorCutoffs.GramLower
public import ConductorCutoffs.EigenvectorBounds

/-! # Exponential decay of the mass of top eigenvectors away from the maximizer -/

namespace ConductorCutoffs.Concentration
open Real Finset Filter Primes Profiles
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι α : Type*} {l : Filter α} {Y X W F G : α → ℝ} {ν : Profile ι}
    {K : Set (Profile ι)} {m : α → Set (Profile ι) → ℝ}
    {r t y c U V p a : ℝ} {b : ι → ℝ}
variable {M d : ℕ} {s u : Finset ℕ} {x : ℕ → ℂ}
open Gram

variable [Fintype ι] [Nonempty ι] {P : Classes ι} {J : α → ℕ → Prop} {Z : α → ℕ → ℂ}

def indexWeight (P : Classes ι) (y : ℝ) (A : ℕ → Prop) (x : ℕ → ℂ) (K : Set (Profile ι)) :=
  energy (restricted P y A K) (modulus x)

omit [Fintype ι] [Nonempty ι] in
theorem index_nn (P : Classes ι) (y : ℝ) (A : ℕ → Prop) (x : ℕ → ℂ) (K : Set (Profile ι)) :
    0 ≤ indexWeight P y A x K := by
  unfold indexWeight energy
  exact sum_nonneg fun _ _ ↦ sq_nonneg _

theorem index_gap (hy : Tendsto Y l atTop) (J : α → ℕ → Prop) (hc : IsClosed K)
    (ho : optimum P 0 ∉ K) :
    limsup (fun i ↦ exponent P (Y i) (J i) K) l < (↑(2*√(∑ j, P.b j)) : EReal) := by
  have he := away P hc ho
  rw [value_zero] at he
  refine (Gram.closed_upper P hy J hc).trans_lt ?_
  have h : entropy P.b = score P.b 0 := by
    funext ξ
    simp [score,entropy]
  rwa [h]

theorem indices (hy : Tendsto Y l atTop) (hj : ∀ᶠ i in l, SignChoice (J i))
    (ht : ∀ᶠ i in l, Top (restricted P (Y i) (J i) Set.univ) (Z i)) :
    Concentrated l Y (fun i ↦ indexWeight P (Y i) (J i) (Z i)) (optimum P 0) := by
  have hs : Sharp l Y (fun i ↦ spectral (restricted P (Y i) (J i) Set.univ))
      (2*√(∑ j, P.b j)) := Gram.global P hy hj
  constructor
  · filter_upwards [ht] with i h
    rw [indexWeight,h.unit]
    exact one_pos
  intro K hc ho
  refine (hs.ratio hy (index_gap hy J hc ho)).mono ?_
  filter_upwards [ht,hs.pos hy] with i h hp
  simp only [indexWeight,h.unit,div_one]
  refine h.fraction (allowed P (Y i) (J i) Set.univ).range ?_ hp
  intro d hd
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := mem_restricted.mp hd
  exact mem_restricted.mpr ⟨h₁,h₂,h₃,h₄,Set.mem_univ _⟩

end
end
end ConductorCutoffs.Concentration
