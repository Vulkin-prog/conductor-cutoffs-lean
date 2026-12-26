module

public import ConductorCutoffs.RegularProfiles

/-! # Prime integral targets for the unmodified pointwise recipe -/

namespace ConductorCutoffs.Cells
open Real Finset Filter MeasureTheory Primes Profiles
open scoped ENNReal NNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} {P : Classes ι} {ν ξ : Profile ι} {y B ε δ η α θ : ℝ} {m n p : ℕ}
variable {t : Finset Cell} {k l : ι × Cell} {f : ι × Cell → ℝ}
open Resonator
variable {L : Finset (Probe ι)} {ρ r : ℝ} {a : Finset ℕ}
variable {G F : ι × Cell → ℝ → ℝ} {w : ι → ℝ → ℝ}
variable [Fintype ι]

def limitValue (P : Classes ι) (t : Finset Cell) (F : ι × Cell → ℝ → ℝ) :=
  ∑ k ∈ tiles t, P.b k.1 * area k.2.a k.2.b (F k)

def readings (ν : Profile ι) (w : ι → ℝ → ℝ) :=
  ∑ j, ∫ x, w j (u x) ∂(ν j : Measure Ray)

def squareTest (P : Classes ι) (G : ι × Cell → ℝ → ℝ) (w : ι → ℝ → ℝ)
    (k : ι × Cell) (x : ℝ) := tune P G k x ^ 2 * w k.1 x

theorem Regular.readings (h : Regular ν B δ t G) (P : Classes ι)
    (hw : ∀ j, Integrable (fun x ↦ w j (u x)) (ν j : Measure Ray)) :
    Cells.readings ν w = limitValue P t (squareTest P G w) := by
  rw [Cells.readings,limitValue,tiles,sum_product]
  refine sum_congr rfl fun j _ ↦ ?_
  have hh := h.integrate j (fun x z ↦ z*w j (u x))
    ((integrable_toReal_rnDeriv_mul_iff (h.ac j)).mpr (hw j)) (fun _ ↦ zero_mul _)
  rw [← integral_toReal_rnDeriv_mul (h.ac j)]
  refine hh.trans (sum_congr rfl fun i hi ↦ ?_)
  rw [i.area,← integral_const_mul]
  refine setIntegral_congr_fun i.meas fun x hx ↦ ?_
  have hp := P.pos j
  have hu := u_pos x
  have hg := h.positive j i hi (u x) ⟨hx.1,hx.2.le⟩
  change _ = P.b j * ((√(u x * G (j,i) (u x) / P.b j) ^ 2 * w j (u x))/u x)
  rw [sq_sqrt (div_nonneg (mul_nonneg hu.le hg) hp.le)]
  field_simp

theorem Regular.reward (h : Regular ν B δ t G) (P : Classes ι) (hi : InBudget ν) :
    magnitude P.b ν = limitValue P t (fun k x ↦ 2*tune P G k x) := by
  rw [magnitude,limitValue,tiles,sum_product]
  refine sum_congr rfl fun j _ ↦ ?_
  have hp := P.pos j
  have hh := h.integrate j (fun x z ↦ √(P.b j*z/u x))
    (integrable_term (hi.1 j) hp.le) (fun _ ↦ by simp)
  rw [term,hh,Finset.mul_sum]
  refine sum_congr rfl fun i hi' ↦ ?_
  rw [i.area,← integral_const_mul,← integral_const_mul]
  exact setIntegral_congr_fun i.meas fun x hx ↦
    (tune_gain hp (u_pos x) (h.positive j i hi' _ ⟨hx.1,hx.2.le⟩)).symm

end
end
end ConductorCutoffs.Cells
