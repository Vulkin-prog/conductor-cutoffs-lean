module

public import ConductorCutoffs.Progressions
public import ConductorCutoffs.TransitionLower
public import ConductorCutoffs.GramLower
public import ConductorCutoffs.PrimeDistribution

/-! # The constants in the examples modulo four -/

namespace ConductorCutoffs.Primes
open Real Finset Filter FreeNumerator.Conduct
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open scoped Topology

theorem share_four (includeTwo j : Bool) :
    Concentration.share (splitFour includeTwo) j = 1/2 := by
  simp [Concentration.share,splitFour]

theorem factor_oneFour : 2*√(∑ j, oneFour.b j) = √2 := by
  rw [half_one,Real.sqrt_div zero_le_one,Real.sqrt_one]
  have h : 0 < √2 := by positivity
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

variable {α : Type*} {l : Filter α} {Y Q : α → ℝ} {J : α → ℕ → Prop}
    {K : α → Data → Region → Prop} {a : ℤ} {δ : ℝ}

/-- The logarithm of the matrix norm on primes 1 modulo 4 has coefficient √2. -/
theorem matrix_four (hy : Tendsto Y l atTop) (hj : ∀ᶠ i in l, SignChoice (J i)) :
    Tendsto (fun i ↦ Gram.exponent oneFour (Y i) (J i) Set.univ) l
      (𝓝 ((√2:ℝ) : EReal)) := by
  simpa only [factor_oneFour] using Gram.global oneFour hy hj

/-- The same coefficient at the second moment in the projection problem. -/
theorem moment_four (hy : Tendsto Y l atTop) (ha : a ≠ 0) (hd : 0 < δ)
    (hw : ∀ᶠ i in l, Transition.Boundary a δ (Y i) (Q i) (J i) (K i)) :
    Tendsto (fun i ↦ Transition.rate oneFour (Y i) (Q i) 0 (J i) (K i) Set.univ) l
      (𝓝 ((√2 : ℝ) : EReal)) := by
  have H := Transition.global oneFour hy ha hd hw (le_refl 0)
  rw [zero_div,Profiles.phi_zero,mul_comm _ (2:ℝ),factor_oneFour] at H
  exact H

end
end
end ConductorCutoffs.Primes
