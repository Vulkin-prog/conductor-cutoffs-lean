module

public import ConductorCutoffs.SecondMean

/-! # Summing the blocks over the two independent dyadic indices -/

namespace ConductorCutoffs
open Finset FreeNumerator FreeNumerator.Conduct Real

@[expose] public section
noncomputable section

variable {X Q M N Z F D A : ℝ} {a k j : ℕ} {w : ℕ → ℝ} {z : Data}
    {κ : Type*} {T : Finset κ} {I J : ℕ → κ → Finset ℕ}

theorem squareSum_congr {u v : ℕ → ℂ} (h : ∀ q ∈ box Q, u q = v q) (w : ℕ → ℝ) :
    squareSum Q w u = squareSum Q w v :=
  sum_congr rfl fun q hq ↦ by rw [h q hq]

theorem squareSum_add (p : Logs X Z) (hq : 0 ≤ Q)
    (hw : ∀ q ∈ box Q, 0 ≤ w q) (ha : 0 ≤ A)
    {S : Finset κ} (hs : (S.card:ℝ) ≤ Z) {u : ℕ → ℂ} (v : κ → ℕ → ℂ)
    (he : ∀ q ∈ box Q, u q = ∑ i ∈ S, v i q)
    (hh : ∀ i ∈ S, squareSum Q w (v i) ≤ bound X Q Z A j) :
    squareSum Q w u ≤ bound X Q Z A (2+j) := by
  calc
    _ ≤ ∑ q ∈ box Q, S.card * ∑ i ∈ S, w q * ‖v i q‖^2 := by
      refine sum_le_sum fun q hq ↦ ?_
      rw [he q hq,← mul_sum,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (Tree.sq_sum ..) (hw q hq)
    _ = S.card * ∑ i ∈ S, squareSum Q w (v i) := by
      rw [← mul_sum,sum_comm]
      rfl
    _ ≤ S.card * (S.card * bound X Q Z A j) :=
      mul_le_mul_of_nonneg_left (sum_pos_bound hh) (by positivity)
    _ ≤ Z^2 * bound X Q Z A j := by
      rw [← mul_assoc,← sq]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2)
        (bound_nn p hq ha _)
    _ = _ := by unfold bound; rw [pow_add]; ring

namespace Proj

def assembled (z : Data) (F D : ℝ) (T : Finset κ) (I J : ℕ → κ → Finset ℕ)
    (q : ℕ) :=
  (q:ℂ) * rectangles q (z.c q) F D (z.α q) z.β T (I q) (J q)

theorem assemble (p : Logs X Z) (b : Parameters X M N Q F D)
    (hz : Data.Ok z M N Q)
    (hw : ∀ q ∈ box Q, 0 ≤ w q) (ha : 0 ≤ A)
    (hg : ∀ R ∈ bands Q, ∀ Y ∈ bands Q,
      squareSum Q w (family z F D R Y T I J) ≤ bound X Q Z A j) :
    squareSum Q w (assembled z F D T I J) ≤ bound X Q Z A (2+(2+j)) := by
  have hh := band_card p b.q b.qx
  refine squareSum_add p b.qp.le hw ha hh
    (fun R q ↦ ∑ Y ∈ bands Q, family z F D R Y T I J q) ?_ ?_
  · intro q hq
    let : NeZero q := ⟨(pos_box hq).ne'⟩
    exact reconstruct (le_box b.qp.le hq) (hz.cop q hq) ..
  · exact fun R hr ↦ squareSum_add p b.qp.le hw ha hh
      (fun Y ↦ family z F D R Y T I J) (fun _ _ ↦ rfl) (hg R hr)

/-- Uniform across all natural index sets for use with the region decomposition. -/
def LayerBound (M N Q F D Z A : ℝ) (z : Data) (w : ℕ → ℝ) (j : ℕ) : Prop :=
  ∀ (T : Finset ℕ) (I J : ℕ → ℕ → Finset ℕ), Layer M N Q T I J →
    squareSum Q w (assembled z F D T I J) ≤ bound (M*N) Q Z A j

theorem light_layers (p : Logs X Z) (b : Parameters X M N Q F D) (hz : Data.Ok z M N Q) :
    LayerBound M N Q F D Z (2 * target X N F D + 1/M) z light (2+(2+(3+ordinary 1))) := by
  intro T I J h
  rw [b.x]
  refine assemble p b hz (fun _ _ ↦ light_nn _) ?_ (fun _ hr _ hy ↦ mean_light p b h hz hr hy)
  have := b.goal_pos
  have := b.mp
  positivity

theorem full_layers (p : Logs X Z) (b : Parameters X M N Q F D) (hz : Data.Ok z M N Q)
    (hk : 0 < k) (ha : 2 ≤ a) (he : 1 ≤ 2^a*(k:ℝ)⁻¹)
    (hm : √N * (slack X k)^2 ≤ M) :
    LayerBound M N Q F D Z (5 * target X N F D) z (fun _ ↦ 1) (2+(2+fullLoss a k)) := by
  intro T I J h
  rw [b.x]
  exact assemble p b hz (fun _ _ ↦ zero_le_one) (by have := b.goal_pos; positivity)
    (fun _ hr _ hy ↦ mean_second p b h hz hr hy hk ha he hm)

end Proj

end
end
end ConductorCutoffs
