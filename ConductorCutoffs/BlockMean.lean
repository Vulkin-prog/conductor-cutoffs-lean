module

public import ConductorCutoffs.ComparisonRates

/-! # Squared block means across the moduli

The weights in the mean are arbitrary and nonnegative. They will be
either 1 or the reciprocal divisor count. The first coefficient sequence
and the intervals may depend on q.
-/

namespace ConductorCutoffs
open Finset FreeNumerator FreeNumerator.Conduct Real

@[expose] public section
noncomputable section

def squareSum (Q : ℝ) (w : ℕ → ℝ) (u : ℕ → ℂ) :=
  ∑ q ∈ box Q, w q * ‖u q‖^2

def bound (X Q Z T : ℝ) (j : ℕ) := Z^j * Q * X^2 * T

/-- A family of rectangle unions with disjoint projections at each modulus. -/
structure Layer {κ : Type*} (M N Q : ℝ) (T : Finset κ)
    (I J : ℕ → κ → Finset ℕ) : Prop where
  sep : Tree.Separate N (box Q) T I
  sub : ∀ q ∈ box Q, ∀ i ∈ T, J q i ⊆ box M
  disjoint : ∀ q ∈ box Q, Set.PairwiseDisjoint ↑T (J q)

variable {j i a k : ℕ} {X Q M N R Y Z F D G A B : ℝ} {w : ℕ → ℝ}
    {κ : Type*} {T : Finset κ} {I J : ℕ → κ → Finset ℕ} {z : Data}

theorem bound_nn (p : Logs X Z) (hq : 0 ≤ Q) (ht : 0 ≤ A) (j : ℕ) :
    0 ≤ bound X Q Z A j := by have := p.pos; unfold bound; positivity

theorem bound_mono (p : Logs X Z) (hq : 0 ≤ Q) (ha : 0 ≤ A)
    (hh : A ≤ B) (hij : i ≤ j) :
    bound X Q Z A i ≤ bound X Q Z B j := by
  have hz := p.pos
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p.one hij) hq) (sq_nonneg _))
    hh ha (by positivity)

theorem Layer.chunks (h : Layer M N Q T I J) (hz : Data.Ok z M N Q)
    (hm : 1 ≤ M) {q : ℕ} (hq : q ∈ box Q) :
    Grids.Chunks M (z.α q) T (J q) := by
  refine ⟨hm,h.sub q hq,h.disjoint q hq,?_⟩
  rw [← l2_sq]
  exact (pow_le_pow_left₀ (sqrt_nonneg _) (hz.second q hq) 2).trans_eq
    (sq_sqrt (zero_le_one.trans hm))

theorem Layer.input (h : Layer M N Q T I J) (hz : Data.Ok z M N Q)
    (b : Parameters X M N Q F D) (hr : R ∈ Proj.bands Q) :
    Sieve.RangeData X Q N R z.β T I :=
  ⟨b.qp,b.qx,b.n,b.nx,(Proj.band_bounds hr).1,(Proj.band_bounds hr).2,h.sep,
    (pow_le_pow_left₀ (sqrt_nonneg _) hz.first 2).trans_eq (sq_sqrt b.np.le)⟩

namespace Proj

def family (z : Data) (F D R Y : ℝ) (T : Finset κ)
    (I J : ℕ → κ → Finset ℕ) (q : ℕ) :=
  block q (z.c q) F D R Y (z.α q) z.β T (I q) (J q)

theorem no_cost (Q : ℝ) (hr : 0 < R) (hy : 0 < Y) (hv : ¬valid F D R Y)
    (z : Data) (w : ℕ → ℝ) (T : Finset κ) (I J : ℕ → κ → Finset ℕ) :
    squareSum Q w (family z F D R Y T I J) = 0 := by
  refine sum_eq_zero fun q hq ↦ ?_
  let : NeZero q := ⟨(pos_box hq).ne'⟩
  simp [family,block_zero hr hy hv]

theorem mean_cost {x : ℕ → ℂ} {g : ℕ → ℝ}
    (p : Logs X Z) (b : Parameters X M N Q F D)
    (hr : 0 < R) (hy : 0 < Y) (hg : 0 ≤ G)
    (he : ∀ q ∈ box Q, w q * ‖x q‖^2 ≤ cost Z M R Y G * g q)
    (hf : ∑ q ∈ box Q, g q ≤ Z^j * Q * factor N R)
    (ht : rate M N R Y G ≤ A) :
    squareSum Q w x ≤ bound X Q Z A (3+j) := by
  refine (sum_le_sum he).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hf (cost_nn p.pos.le b.mp.le hr.le hy.le hg)).trans ?_
  rw [cost_rate b hr hy,bound]
  exact mul_le_mul_of_nonneg_left ht (mul_nonneg
    (mul_nonneg (pow_nonneg p.pos.le _) b.qp.le) (sq_nonneg _))

def light (q : ℕ) := (divisorCount q)⁻¹

theorem light_nn (q : ℕ) : 0 ≤ light q := inv_nonneg.mpr (divisorCount_nn _)

theorem mean_light (p : Logs X Z) (b : Parameters X M N Q F D)
    (h : Layer M N Q T I J) (hz : Data.Ok z M N Q)
    (hr : R ∈ bands Q) (hy : Y ∈ bands Q) :
    squareSum Q light (family z F D R Y T I J) ≤
      bound X Q Z (2 * target X N F D + 1/M) (3+ordinary 1) := by
  have hr' := cover_pos hr
  have hy' := cover_pos hy
  by_cases hv : valid F D R Y
  · refine mean_cost p b hr' hy' zero_le_one ?_ (band_one p (h.input hz b hr) 1)
      (rate_one b hr' hy' hv)
    intro q hq
    have hh := unweighted_choice p (h.chunks hz b.m hq) (pos_box hq)
      ((le_box b.qp.le hq).trans (by linarith [b.qx])) hr' hy' (z.c q) F D z.β (I q)
    refine (mul_le_mul_of_nonneg_left hh (light_nn _)).trans_eq ?_
    have ht := zero_lt_one.trans_le (divisorCount_one_le (pos_box hq))
    rw [light,mul_left_comm _ (divisorCount q),inv_mul_cancel_left₀ ht.ne']
  · rw [no_cost Q hr' hy' hv]
    exact bound_nn p b.qp.le (add_nonneg (by have := b.goal_pos; positivity)
      (one_div_pos.mpr b.mp).le) _

end Proj

end
end
end ConductorCutoffs
