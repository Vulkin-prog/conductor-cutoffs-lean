module

public import ConductorCutoffs.MomentTransfer

/-! # The two upper bounds in Theorem 1.1

The regions and coefficient data are those of FreeNumerator. The
discrepancy is the difference of the two sums on exactly the same
region, with nonunit values of m retained.
-/

namespace ConductorCutoffs
open Finset FreeNumerator FreeNumerator.Conduct Real

@[expose] public section
noncomputable section

/-- The nonnegative normalized value at one modulus. -/
def sizeAt (Q X : ℝ) (u : ℕ → ℂ) (q : ℕ) := Q / X * ‖u q‖

/-- The paper's moment, with unchanged denominator when S is restricted. -/
def moment (S : Finset ℕ) (Q X p : ℝ) (u : ℕ → ℂ) :=
  ((∑ q ∈ S, (sizeAt Q X u q)^p) / Q) ^ (1 / p)

/-- The full dyadic moment. -/
def errorMean (X Q F D p : ℝ) (z : Data) (u : Region) :=
  moment (box Q) Q X p (discrepancy z u F D)

variable {X Q M N Z F D A p η : ℝ} {a k j : ℕ} {w : ℕ → ℝ} {z : Data} {u : Region}

theorem sizeAt_nn (hq : 0 ≤ Q) (hx : 0 ≤ X) (v : ℕ → ℂ) (q : ℕ) :
    0 ≤ sizeAt Q X v q := mul_nonneg (div_nonneg hq hx) (norm_nonneg _)

theorem moment_sq (S : Finset ℕ) (Q X p : ℝ) (v : ℕ → ℂ)
    (hq : 0 ≤ Q) (hx : 0 ≤ X) :
    moment S Q X p v ^ 2 = ((∑ q ∈ S, (sizeAt Q X v q)^p) / Q) ^ (2 / p) := by
  have he := div_nonneg
    (sum_nonneg (s := S) fun q _ ↦ rpow_nonneg (sizeAt_nn hq hx v q) p) hq
  rw [moment,← rpow_mul_natCast he]
  congr 1
  push_cast
  ring

theorem normalize_mean (b : Parameters X M N Q F D)
    (hw : ∀ q ∈ box Q, 0 ≤ w q)
    (he : squareSum Q w (scaled z u F D) ≤ bound X Q Z A j) :
    ∑ q ∈ box Q, w q * (sizeAt Q X (discrepancy z u F D) q)^2 ≤ Q * (Z^j * A) := by
  have hx := b.xp
  have hq := b.qp
  calc
    _ ≤ ∑ q ∈ box Q, (w q * ‖scaled z u F D q‖^2) / X^2 := by
      refine sum_le_sum fun q hd ↦ ?_
      rw [sizeAt,scaled,norm_mul,Complex.norm_natCast,mul_pow,div_pow,mul_pow]
      have h := (mem_box hq.le).mp hd
      rw [div_mul_eq_mul_div,← mul_div_assoc]
      gcongr
      exact hw q hd
      exact h.1.le
    _ ≤ bound X Q Z A j / X^2 := by rw [← sum_div]; exact div_le_div_of_nonneg_right he (sq_nonneg _)
    _ = _ := by unfold bound; field_simp

theorem log_allowance (hx : 1 ≤ X) : Logs X (logarithm X) := by
  have ht := log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ 2*X)
  have he := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at he
  refine ⟨hx,?_,?_⟩ <;> unfold logarithm <;> norm_num at * <;> linarith

def lightLoss : ℕ := 2+(2+(2+(3+Proj.ordinary 1)))
def firstLoss (p : ℝ) := lightLoss + divisorLoss (p/2)
def secondLoss (a k : ℕ) := 2+(2+(2+Proj.fullLoss a k))

/-- The same weighted square estimate controls every lower exponent. -/
theorem weighted_square (b : Parameters X M N Q F D) (hz : Data.Ok z M N Q)
    (hu : Region.Ok u M N Q) :
    ∑ q ∈ box Q, Proj.light q * (sizeAt Q X (discrepancy z u F D) q)^2 ≤
      Q * ((logarithm X)^lightLoss * (2 * target X N F D + 1/M)) := by
  have p := log_allowance b.xone
  have ht := b.goal_pos
  have hm := b.mp
  exact normalize_mean b (fun _ _ ↦ Proj.light_nn _) (Layers.mean p b hu
    (fun _ _ ↦ Proj.light_nn _) (by positivity) (Proj.light_layers p b hz))

/-- Theorem 1.1, (first), with an explicit exponent depending only on p. -/
theorem comparison_first (hp : 1 ≤ p) (hp' : p < 2)
    (b : Parameters X M N Q F D) (hz : Data.Ok z M N Q) (hu : Region.Ok u M N Q) :
    errorMean X Q F D p z u ^ 2 ≤
      (logarithm X)^firstLoss p * (2 * target X N F D + 1/M) := by
  have hl := log_allowance b.xone
  have he := interpolate_weight (x := sizeAt Q X (discrepancy z u F D))
    (w := divisorCount) b.qp (by linarith : 1/2 ≤ p/2) (by linarith)
    (fun q _ ↦ sizeAt_nn b.qp.le b.xp.le _ q)
    (fun _ h ↦ zero_lt_one.trans_le (divisorCount_one_le (pos_box h)))
    (one_le_pow₀ hl.one) (weighted_square b hz hu) (mean_power hl b.qp b.qx _)
  rw [show 2*(p/2) = p by ring,inv_div] at he
  rw [errorMean,moment_sq _ _ _ _ _ b.qp.le b.xp.le,firstLoss,pow_add,mul_right_comm]
  exact he

theorem comparison_second_explicit
    (b : Parameters X M N Q F D) (hz : Data.Ok z M N Q) (hu : Region.Ok u M N Q)
    (hk : 0 < k) (ha : 2 ≤ a) (he : 1 ≤ 2^a*(k:ℝ)⁻¹)
    (hm : √N * (slack X k)^2 ≤ M) :
    errorMean X Q F D 2 z u ^ 2 ≤ (logarithm X)^secondLoss a k * (5 * target X N F D) := by
  have p := log_allowance b.xone
  have ht := b.goal_pos
  have hh := normalize_mean b (fun _ _ ↦ zero_le_one) (Layers.mean p b hu
    (fun _ _ ↦ zero_le_one) (by positivity) (Proj.full_layers p b hz hk ha he hm))
  simp only [one_mul] at hh
  rw [errorMean,moment_sq _ _ _ _ _ b.qp.le b.xp.le,div_self (by norm_num : (2:ℝ) ≠ 0),
    rpow_one,div_le_iff₀ b.qp,mul_comm _ Q]
  simp only [rpow_two]
  exact hh

/-- Theorem 1.1, (second). The quantifier for the exponent is outside
all lengths, cutoffs, coefficients and regions. -/
theorem comparison_second (hη : 0 < η) :
    ∃ B : ℕ, ∀ {X M N Q F D : ℝ} {z : Data} {u : Region},
      Parameters X M N Q F D → Data.Ok z M N Q → Region.Ok u M N Q →
      N ^ (1/2+η : ℝ) ≤ M →
      errorMean X Q F D 2 z u ^ 2 ≤ (logarithm X)^B * (5 * target X N F D) := by
  obtain ⟨k,hk⟩ := choose_moment hη
  have hp : 0 < k := lt_of_lt_of_le (by decide) hk.1
  obtain ⟨a,ha,he⟩ := choose_exponent hp
  exact ⟨secondLoss a k,fun b hz hu hl ↦
    comparison_second_explicit b hz hu hp ha he (available b hk hl)⟩

end
end
end ConductorCutoffs
