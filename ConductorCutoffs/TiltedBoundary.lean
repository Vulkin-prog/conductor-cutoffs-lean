module

public import ConductorCutoffs.TiltedPrices
public import ConductorCutoffs.ProfileSlope

/-! # The exponential moment of the normalized discrepancy -/

namespace ConductorCutoffs.Tilted
open Real Finset Filter FreeNumerator FreeNumerator.Conduct Sieve Proj
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Primes Profiles Euler
variable {ι : Type*} [Fintype ι] (P : Classes ι) (W : Trial ι) {A ε y X M N F D Q : ℝ}
    {z : Data} {u : Region}

theorem all_lengths (hA : 0 < A) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ {X M N Q F D : ℝ}, Parameters X M N Q F D →
      X ≤ (exp y)^A → max F D ≤ exp y → ∀ {z : Data} {u : Region}, z.Ok M N Q → u.Ok M N Q →
        ∑ q ∈ box Q with P.admissible q,
          perturb P W y q * sizeAt Q X (discrepancy z u F D) q ^ 2 ≤
            Q * (2*target X N F D + 1/M) * exp ((W.z+I P.b W + ε)*S y) := by
  have hd : 0 < ε/4 := by positivity
  filter_upwards [prices P W hA hd,log_cost hA 12 hd] with y hp hl X M N Q F D b hx hc z u hz hu
  have h₁ := b.goal_pos
  have h₂ := b.mp
  have h₃ := b.qp
  refine ((hp hx b.nx).mean b hc hz hu).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hl X b.xone hx) (by positivity : 0 ≤ 2*target X N F D + 1/M))
      h₃.le) (by positivity)) ?_
  apply le_of_eq
  rw [← exp_add,show (W.z+I P.b W+ε)*S y =
    (ε/4)*S y + ((W.z+ε/4)*S y+(I P.b W+2*(ε/4))*S y) by ring,exp_add ((ε/4)*S y)]
  ring

def boundary (V Q : ℝ) (z : Data) (u : Region) (q : ℕ) :=
  √V * sizeAt Q (V^3) (discrepancy z u V V) q

theorem boundary_nn {V : ℝ} (hv : 0 ≤ V) (hq : 0 ≤ Q) (z : Data) (u : Region) (q : ℕ) :
    0 ≤ boundary V Q z u q :=
  mul_nonneg (sqrt_nonneg _) (sizeAt_nn hq (by positivity) _ _)

theorem boundary_parameters {V : ℝ} (hv : 1 ≤ V) (hq : 1 ≤ Q) (hu : Q ≤ V^3) :
    Parameters (V^3) V (V^2) Q V V :=
  ⟨by ring,hv,one_le_pow₀ hv,hq,hu,hv,hv⟩

theorem boundary_target {V : ℝ} (hv : 0 < V) :
    V * (2*target (V^3) (V^2) V V + 1/V) = 7 := by
  rw [target,min_self,max_self]
  field_simp
  ring

/-- Equation (mgf) with fixed tolerance. No lower power bound on Q is used. -/
theorem mgf (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ {Q : ℝ}, 1 ≤ Q → Q ≤ (exp y)^3 →
      ∀ {z : Data} {u : Region}, z.Ok (exp y) ((exp y)^2) Q → u.Ok (exp y) ((exp y)^2) Q →
        ∑ q ∈ box Q with P.admissible q,
          exp (-S y * pairing (emp P y q) W) * boundary (exp y) Q z u q ^ 2 ≤
            Q * exp ((W.z + I P.b W + ε)*S y) := by
  have he' : 0 < ε/2 := by positivity
  filter_upwards [all_lengths P W (A := 3) (by norm_num) he',eventually_gt_atTop 1,
    absorb 7 (show W.z + I P.b W + ε/2 < W.z + I P.b W + ε by linarith)]
    with y hm hy h Q hq hu z u hz ht
  have b := boundary_parameters (one_le_exp_iff.mpr (zero_le_one.trans hy.le)) hq hu
  have hx : (exp y)^3 ≤ (exp y)^(3:ℝ) := by norm_cast
  have hh := hm b hx (max_self _).le hz ht
  simp_rw [boundary,mul_pow,sq_sqrt (exp_pos y).le,← perturb_eq P W hy,
    mul_left_comm (perturb P W y _) (exp y),← mul_sum]
  refine (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (zero_le_one.trans hq))
  rw [← boundary_target (exp_pos y)]
  ring

def neutralTest : Trial Unit where
  z := 1
  pos := one_pos
  tests _ := ⟨fun _ ↦ 0,continuous_const,by simp [HasCompactSupport,tsupport,Function.support],
      fun x ↦ by simpa using u_pos x⟩

theorem neutral_cost : I Primes.all.b neutralTest = 1 := by
  simp [I,neutralTest,price_zero,Primes.all]

theorem neutral_value (hy : 1 < y) (q : ℕ) :
    perturb Primes.all neutralTest y q = 1 := by
  rw [perturb_eq Primes.all neutralTest hy]
  simp [pairing,neutralTest]

/-- Equation (uniform). -/
theorem uniform (hA : 0 < A) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ {X M N Q F D : ℝ}, Parameters X M N Q F D →
      X ≤ (exp y)^A → max F D ≤ exp y → ∀ {z : Data} {u : Region}, z.Ok M N Q → u.Ok M N Q →
        errorMean X Q F D 2 z u ^ 2 ≤
            exp ((2+ε)*S y) * (target X N F D + 1/M) := by
  filter_upwards [all_lengths Primes.all neutralTest hA (show 0 < ε/2 by positivity),
    eventually_gt_atTop 1,absorb 2 (show 2 + ε/2 < 2+ε by linarith)]
    with y hm hy hh X M N Q F D b hx hc z u hz hu
  have ht := b.goal_pos
  have hp := b.mp
  have H := hm b hx hc hz hu
  have hv : neutralTest.z + I Primes.all.b neutralTest = 2 := by
    rw [neutral_cost]
    norm_num [neutralTest]
  simp only [hv,all_admissible,filter_true,neutral_value hy,one_mul] at H
  rw [errorMean,moment_sq _ _ _ _ _ b.qp.le b.xp.le,div_self (by norm_num : (2:ℝ) ≠ 0),rpow_one]
  simp_rw [Real.rpow_two]
  rw [div_le_iff₀ b.qp]
  refine H.trans ?_
  rw [mul_comm _ Q, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ b.qp.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ target X N F D + 1/M))
  nlinarith [mul_pos (one_div_pos.mpr hp) (exp_pos ((2+ε/2)*S y))]

end
end
end ConductorCutoffs.Tilted
