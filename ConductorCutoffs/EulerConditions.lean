module

public import ConductorCutoffs.EulerPrice
public import ConductorCutoffs.EulerSecond

/-! # Verification of both local ratio inequalities for the empirical weights -/

namespace ConductorCutoffs.Euler
open Finset Filter Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Primes Profiles
variable {ι : Type*} [Fintype ι] (P : Classes ι) (W : Trial ι) {p n : ℕ} {y : ℝ}

structure Perturbation (y : ℝ) (v : ℕ → ℝ) : Prop where
  tilt : Tilt v
  small : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ y → v p = 1
  bound : ∀ p : ℕ, p.Prime → v p ≤ exp (allowance W / S y)

theorem shifted (hy : 1 < y) : Perturbation W y (perturb P W y) :=
  ⟨perturb_tilt P W y,fun _ hp h ↦ perturb_small P W hp h,
    fun _ hp ↦ perturb_bound P W hy hp⟩

theorem neutral (hy : 1 < y) : Perturbation W y (fun _ ↦ 1) :=
  ⟨⟨fun _ ↦ zero_lt_one,fun _ _ ↦ by simp⟩,fun _ _ _ ↦ rfl,
    fun _ _ ↦ one_le_exp_iff.mpr (div_nonneg (allowance_nn W) (S_pos hy).le)⟩

theorem inv_sqrt_le (hp : p.Prime) : (√(p:ℝ))⁻¹ ≤ 3/4 := by
  have hn : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h : (0:ℝ) < p := by linarith
  rw [← sq_le_sq₀ (by positivity) (by norm_num),inv_pow,sq_sqrt h.le,← one_div,div_le_iff₀ h]
  linarith

theorem uniform_conditions :
    ∀ᶠ y : ℝ in atTop, ∀ {v : ℕ → ℝ}, Perturbation W y v →
      Conditions P.admissible (mainWeight P W y) v Z := by
  filter_upwards [price_upper P W,eventually_ge_atTop (16:ℝ),
    (perturb_limit W).eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with y hu hy hl v hv
  change exp (allowance W / S y) < 2 at hl
  have hW := main_tilt P W y
  have hs : ∀ p : ℕ, p.Prime → (mainWeight P W y p * v p / p)^2 ≤ 4/p := by
    intro p hp
    have hn := (Nat.cast_pos (α := ℝ)).mpr hp.pos
    have hw := hW.pos hp.pos
    have hv' := hv.tilt.pos hp.pos
    have h : mainWeight P W y p * v p / p ≤ √(p:ℝ) * 2 / p := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul (hu p hp) ((hv.bound p hp).trans hl.le) hv'.le (sqrt_nonneg _)) hn.le
    refine (pow_le_pow_left₀ (by positivity) h 2).trans_eq ?_
    rw [div_pow,mul_pow,sq_sqrt hn.le]
    field_simp
    ring
  refine ⟨P.down,hW,hv.tilt,Z_tilt,price_ge P W y,Z_ge,fun p hp ↦ ?_,hs⟩
  have hn := (Nat.cast_pos (α := ℝ)).mpr hp.pos
  rcases le_or_gt (p:ℝ) y with h|h
  · rw [price_small P W hp h,hv.small p hp h,mul_one]
    refine le_trans (le_of_eq ?_) (inv_sqrt_le hp)
    have := sqrt_pos_of_pos hn
    field_simp
    nlinarith [sq_sqrt hn.le]
  have hw := hW.pos hp.pos
  have hv' := hv.tilt.pos hp.pos
  rw [← sq_le_sq₀ (by positivity) (by norm_num)]
  exact (hs p hp).trans ((div_le_iff₀ hn).mpr (by linarith))

end
end
end ConductorCutoffs.Euler
