module

public import ConductorCutoffs.TransitionDomain

/-! # The normalization at the boundary, with the original error moment -/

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

theorem scale (hm : 0 ≤ M) (hq : 0 ≤ Q) (hx : 0 ≤ X) (hp : 0 < p) :
    moment T Q p (fun q ↦ √M * sizeAt Q X F q) =
      M * ConductorCutoffs.moment T Q X p F ^ 2 := by
  have he := div_nonneg
    (sum_nonneg (s := T) fun q _ ↦ rpow_nonneg (sizeAt_nn hq hx F q) p) hq
  rw [moment,moment_sq _ _ _ _ _ hq hx]
  simp only [Real.mul_rpow (sqrt_nonneg M) (sizeAt_nn hq hx F _),← mul_sum,
    mul_div_assoc,Real.mul_rpow (by positivity : 0 ≤ (√M)^p) he,
    ← Real.rpow_mul (sqrt_nonneg M),mul_div_cancel₀ _ hp.ne',Real.rpow_two,sq_sqrt hm]

theorem boundary_scale (hv : 0 ≤ V) (hq : 0 ≤ Q) (hp : 0 < p) :
    moment T Q p (boundary V Q z u) =
      V * ConductorCutoffs.moment T Q (V^3) p (discrepancy z u V V)^2 :=
  scale hv hq (by positivity) hp

theorem extended_scale (hm : 0 ≤ M) (hq : 0 ≤ Q) (hp : 0 < p) :
    moment T Q p (Signs.extended M y Q z u) =
      M * ConductorCutoffs.moment T Q (M*(exp y)^2) p (discrepancy z u (exp y) (exp y))^2 :=
  scale hm hq (by positivity) hp

theorem boundary_target (hv : 0 < V) :
    ConductorCutoffs.target (V^3) (V^2) V V = 3/V := by
  rw [ConductorCutoffs.target,min_self,max_self]
  field_simp
  ring

theorem log_cost (hy : 1 ≤ y) :
    logarithm ((exp y)^3) ≤ (2:ℝ)^23*y := by
  have he := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  rw [logarithm,log_mul (by norm_num) (by positivity),log_pow,log_exp]
  norm_num
  linarith

theorem boundary_parameters (hv : 1 ≤ V) (hQ : 1 ≤ Q) (hu : Q ≤ V^3) :
    Parameters (V^3) V (V^2) Q V V :=
  ⟨by ring,hv,one_le_pow₀ hv,hQ,hu,hv,hv⟩

theorem price_first (hy : 1 ≤ y) (hQ : 1 ≤ Q) (hu : Q ≤ (exp y)^3)
    (hp : 1 ≤ p) (hp' : p < 2)
    (hz : z.Ok (exp y) ((exp y)^2) Q) (hr : u.Ok (exp y) ((exp y)^2) Q) :
    moment (box Q) Q p (boundary (exp y) Q z u) ≤ 7 * ((2:ℝ)^23*y)^firstLoss p := by
  have hv := exp_pos y
  have b := boundary_parameters (one_le_exp_iff.mpr (zero_le_one.trans hy)) hQ hu
  have he := comparison_first hp hp' b hz hr
  rw [boundary_target hv] at he
  rw [boundary_scale hv.le (zero_le_one.trans hQ) (zero_lt_one.trans_le hp)]
  refine (mul_le_mul_of_nonneg_left he hv.le).trans ?_
  calc
    _ = 7 * (logarithm ((exp y)^3))^firstLoss p := by field_simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (log_allowance b.xone).pos.le (log_cost hy) _) (by norm_num)

omit [Fintype ι] in
theorem fixed_upper (hy : 1 ≤ y) (hQ : 1 ≤ Q) (hu : Q ≤ (exp y)^3)
    (hp : 1 ≤ p) (hp' : p < 2) (A : ℕ → Prop) (K : Data → Region → Prop) (O : Set (Profile ι)) :
    7*((2:ℝ)^23*y)^firstLoss p ∈ upperBounds (values P y Q p A K O) := by
  have hy' := zero_le_one.trans hy
  have hq := zero_le_one.trans hQ
  rintro a (rfl|⟨z,u,hz,hr,_,rfl⟩)
  · positivity
  exact (moment_mono (fun _ h ↦ (mem_selected.mp h).1.1) (boundary_nn (exp_pos y).le hq z u)
    hq (zero_lt_one.trans_le hp)).trans (price_first hy hQ hu hp hp' hz hr)

end
end
end ConductorCutoffs.Transition
