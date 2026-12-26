module

public import ConductorCutoffs.TransitionScale

/-! # The extended boundary and the prescribed choice of modulus scale -/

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

variable {M V X : ℝ} {F : ℕ → ℂ}
variable {ξ c d w : ℝ} {k : ℕ}

def longer (y ξ : ℝ) : ℝ := ⌈exp y * exp ((2-ξ)*S y)⌉₊

theorem longer_integral (y ξ : ℝ) : Signs.IntegralLength (longer y ξ) := ⟨_,rfl⟩

theorem longer_bounds (hy : 1 < y) (hx : ξ ≤ 2) :
    exp y ≤ longer y ξ ∧ longer y ξ ≤ 2 * (exp y * exp ((2-ξ)*S y)) := by
  have hh := S_pos hy
  have he := one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr hx) hh.le)
  have hl := le_mul_of_one_le_right (exp_pos y).le he
  have hw := (one_le_exp_iff.mpr (zero_lt_one.trans hy).le).trans hl
  exact ⟨hl.trans (Nat.le_ceil _),
    (Nat.ceil_lt_add_one (zero_le_one.trans hw)).le.trans (by linarith)⟩

theorem extended_target (hv : 0 < V) (hm : V ≤ M) :
    M * ConductorCutoffs.target (M*V^2) (V^2) V V = 2*(M/V)+1 := by
  have hp := hv.trans_le hm
  rw [ConductorCutoffs.target,min_self,max_self]
  field_simp
  ring

theorem scale_length (hy : 1 ≤ y) (hm : exp y ≤ M) :
    exp ((1+1/2)*y) ≤ √(M*(exp y)^2) ∧ √(M*(exp y)^2) ≤ M*(exp y)^2 := by
  have hv := one_le_exp_iff.mpr (zero_le_one.trans hy)
  have hx := one_le_mul_of_one_le_of_one_le (hv.trans hm) (one_le_pow₀ hv : 1 ≤ (exp y)^2)
  constructor
  · rw [← sq_le_sq₀ (exp_pos _).le (sqrt_nonneg _),sq_sqrt (zero_le_one.trans hx)]
    refine le_trans (b := exp y*(exp y)^2) ?_ (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
    rw [sq,sq,← exp_add,← exp_add,← exp_add]
    apply exp_le_exp.mpr
    linarith
  exact sqrt_le_iff.mpr ⟨zero_le_one.trans hx,le_self_pow₀ hx (by decide)⟩

theorem longer_window (hx : 0 < ξ) (hx' : ξ ≤ 2) :
    ∀ᶠ y : ℝ in atTop, Signs.IntegralLength (exp y) →
    Signs.Window 2 (1/2) y (longer y ξ) √(longer y ξ*(exp y)^2) := by
  filter_upwards [eventually_gt_atTop 1,S_top.eventually (Signs.const_small 2 hx)] with y hy h hv
  obtain ⟨h₁,h₂⟩ := longer_bounds hy hx'
  obtain ⟨h₃,h₄⟩ := scale_length hy.le h₁
  refine ⟨hv,longer_integral ..,h₁,h₂.trans ?_,h₃,h₄⟩
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq (by rw [← exp_add]; ring_nf)

theorem price_longer (hy : 1 < y) (hx : ξ ≤ 2)
    (hm : exp y ≤ M) (hu : M ≤ longer y ξ) :
    M * ConductorCutoffs.target (M*(exp y)^2) ((exp y)^2) (exp y) (exp y) ≤
      5*exp ((2-ξ)*S y) := by
  have he := hu.trans (longer_bounds hy hx).2
  have hh : M/exp y ≤ 2*exp ((2-ξ)*S y) := (div_le_iff₀ (exp_pos y)).mpr (by linarith)
  rw [extended_target (exp_pos y) hm]
  linarith [one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr hx) (S_pos hy).le)]

theorem cost_longer (hx' : ξ ≤ 2) (hd : d < ξ) :
    ∀ᶠ y : ℝ in atTop, ∀ {M : ℝ}, exp y ≤ M → M ≤ longer y ξ →
      M * (exp (d*S y) * ConductorCutoffs.target (M*(exp y)^2) ((exp y)^2) (exp y) (exp y)) ≤
        exp ((2-(ξ-d)/2)*S y) := by
  filter_upwards [eventually_gt_atTop 1,
    S_top.eventually (Signs.const_small 5 (show 0 < (ξ-d)/2 by linarith))]
    with y hy hw M hm hu
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (price_longer hy hx' hm hu) (exp_pos _).le).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (exp_pos _).le)
    (exp_pos _).le).trans_eq ?_
  rw [← exp_add,← exp_add]
  ring_nf

end
end
end ConductorCutoffs.Transition
