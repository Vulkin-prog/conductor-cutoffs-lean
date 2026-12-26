module

public import ConductorCutoffs.TransitionLengths
public import ConductorCutoffs.SignLower

/-! # A power on the exponential scale survives increasing the first length -/

namespace ConductorCutoffs.Transition
open Real Finset Filter FreeNumerator FreeNumerator.Conduct Primes Profiles
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} {y Q t p ε δ R : ℝ} {T : Finset ℕ}
    {z : Data} {u : Region}
variable {a : ℤ} {A J : ℕ → Prop} {K : Data → Region → Prop} {s : Finset ℕ}
    {O : Set (Profile ι)} {ν : Profile ι}
open Tilted

variable {M V X : ℝ} {F : ℕ → ℂ}
variable {ξ c d w : ℝ} {k : ℕ}

def units (a : ℤ) (Q : ℝ) (J : ℕ → Prop) :=
  (box Q).filter fun q ↦ J q ∧ q.Coprime a.natAbs

theorem units_eq (a : ℤ) (y Q : ℝ) (J : ℕ → Prop) :
    Signs.family Primes.all a y Q J Set.univ = units a Q J := by
  ext q
  simp only [Signs.family,mem_selected,all_admissible,units,mem_filter,Set.mem_univ,and_true]

def restrictedMean (a : ℤ) (M y Q : ℝ) (J : ℕ → Prop) (z : Data) (u : Region) :=
  ConductorCutoffs.moment (units a Q J) Q (M*(exp y)^2) 2 (discrepancy z u (exp y) (exp y))

def Excess (a : ℤ) (M y Q : ℝ) (J : ℕ → Prop) (s : Finset ℕ) (H : ℝ) :=
  ∃ (z : Data) (u : Region), z.Ok M ((exp y)^2) Q ∧ u.Ok M ((exp y)^2) Q ∧
    Signs.Common a M y s z u ∧
    H * ConductorCutoffs.target (M*(exp y)^2) ((exp y)^2) (exp y) (exp y) ≤
      restrictedMean a M y Q J z u ^ 2

theorem from_witness (hy : 0 ≤ y) (hd : 0 ≤ δ) (hw : Signs.Window 2 δ y M Q)
    (h : M * (w * ConductorCutoffs.target (M*(exp y)^2) ((exp y)^2) (exp y) (exp y)) ≤ R)
    (hE : Signs.Witness a M y Q (exponent 0 y) s (Signs.family Primes.all a y Q J Set.univ) R) :
    Excess a M y Q J s w := by
  have hm := (exp_pos y).trans_le hw.lower
  obtain ⟨z,u,hz,hu,hc,he⟩ := hE
  rw [units_eq,show exponent 0 y = 2 by simp [exponent],
    extended_scale hm.le (zero_le_one.trans (hw.one hd hy)) (by norm_num)] at he
  exact ⟨z,u,hz,hu,hc,le_of_mul_le_mul_left (h.trans he) hm⟩

/-- Uniform in the length up to the ceiling and the admissible modulus scale. -/
theorem extended_excess (ha : a ≠ 0) (hδ : 0 < δ) (hx : ξ ≤ 2) (hd : d < ξ) :
    ∀ᶠ y : ℝ in atTop, ∀ {M Q : ℝ} {J : ℕ → Prop} {s : Finset ℕ},
      Signs.Window 2 δ y M Q → M ≤ longer y ξ → SignChoice J → Signs.Allowed M s →
      Excess a M y Q J s (exp (d*S y)) := by
  have hh : 2-(ξ-d)/2 < magnitude Primes.all.b (optimal 0) - 0*mass (optimal 0) := by
    have hu := single_max 0
    rw [phi_zero] at hu
    change 2-(ξ-d)/2 < magnitude single (optimal 0) - 0*mass (optimal 0)
    linarith
  filter_upwards [Signs.open_estimate Primes.all ha (le_refl (0:ℝ)) hδ (optimal_budget 0)
    isOpen_univ (Set.mem_univ _) hh 2,cost_longer hx hd,eventually_ge_atTop (0:ℝ)]
    with y hw hm hy M Q J s w hu hj hs
  exact from_witness hy hδ.le w (hm w.lower hu) (hw w hj hs)

theorem longer_excess (ha : a ≠ 0) (hx : 0 < ξ) (hx' : ξ ≤ 2) (hd : d < ξ) :
    ∀ᶠ y : ℝ in atTop, Signs.IntegralLength (exp y) →
      ∀ {J : ℕ → Prop} {s : Finset ℕ}, SignChoice J → Signs.Allowed (longer y ξ) s →
      Excess a (longer y ξ) y √(longer y ξ*(exp y)^2) J s (exp (d*S y)) := by
  filter_upwards [longer_window hx hx',extended_excess ha (by norm_num : (0:ℝ)<1/2) hx' hd]
    with y hw he hy J s hj hs
  exact he (hw hy) le_rfl hj hs

end
end
end ConductorCutoffs.Transition
