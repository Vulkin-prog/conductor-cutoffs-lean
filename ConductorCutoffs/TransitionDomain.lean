module

public import ConductorCutoffs.SignLower
public import ConductorCutoffs.TransitionConsequences

/-! # Domains of the variational principle and the two common sign classes -/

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

structure Boundary (a : ℤ) (δ y Q : ℝ) (A : ℕ → Prop) (K : Data → Region → Prop) : Prop where
  integral : Signs.IntegralLength (exp y)
  low : exp ((1+δ)*y) ≤ Q
  high : Q ≤ (exp y)^3
  moduli : ∃ J : ℕ → Prop, SignChoice J ∧ ∀ q, J q → q.Coprime a.natAbs → A q
  data : ∃ s, Signs.Allowed (exp y) s ∧ ∀ z u, Signs.Common a (exp y) y s z u → K z u

theorem general (hV : Signs.IntegralLength (exp y)) (h : exp ((1+δ)*y) ≤ Q)
    (hu : Q ≤ (exp y)^3) (a : ℤ) :
    Boundary a δ y Q (fun _ ↦ True) (fun _ _ ↦ True) :=
  ⟨hV,h,hu,⟨_,SignChoice.trivial,fun _ _ _ ↦ trivial⟩,
    ⟨_,Signs.full_allowed _,fun _ _ _ ↦ trivial⟩⟩

theorem signs (hV : Signs.IntegralLength (exp y)) (h : exp ((1+δ)*y) ≤ Q)
    (hu : Q ≤ (exp y)^3) (a : ℤ) (hJ : SignChoice J) (hs : Signs.Allowed (exp y) s) :
    Boundary a δ y Q (fun q ↦ J q ∧ q.Coprime a.natAbs) (Signs.Common a (exp y) y s) :=
  ⟨hV,h,hu,⟨J,hJ,fun _ hj hc ↦ ⟨hj,hc⟩⟩,⟨s,hs,fun _ _ h ↦ h⟩⟩

theorem Boundary.window (h : Boundary a δ y Q A K) : Signs.Window 0 δ y (exp y) Q :=
  ⟨h.integral,h.integral,le_rfl,by simp,h.low,h.high.trans_eq (by ring)⟩

theorem extended_boundary (z : Data) (u : Region) :
    Signs.extended (exp y) y Q z u = boundary (exp y) Q z u := by
  funext q
  rw [Signs.extended,boundary,show exp y*(exp y)^2 = (exp y)^3 by ring]

omit [Fintype ι] in
theorem realize (hQ : 0 < Q) (hp : 0 < p)
    (hj : ∀ q, J q → q.Coprime a.natAbs → A q)
    (hs : ∀ z u, Signs.Common a (exp y) y s z u → K z u)
    (hw : Signs.Witness a (exp y) y Q p s (Signs.family P a y Q J O) R) :
    ∃ x ∈ values P y Q p A K O, R ≤ x := by
  obtain ⟨z,u,hz,hu,hc,hr⟩ := hw
  refine ⟨_,Or.inr ⟨z,u,hz,hu,hs z u hc,rfl⟩,?_⟩
  rw [extended_boundary] at hr
  refine hr.trans (moment_mono ?_ (boundary_nn (exp_pos y).le hQ.le _ _) hQ.le hp)
  intro q hq
  obtain ⟨ht,⟨hm,hk⟩,hf⟩ := mem_selected.mp hq
  exact mem_selected.mpr ⟨ht,hj q hm hk,hf⟩

end
end
end ConductorCutoffs.Transition
