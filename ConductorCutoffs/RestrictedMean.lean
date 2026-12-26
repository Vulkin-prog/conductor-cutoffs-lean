module

public import ConductorCutoffs.RestrictedLayer

/-! # From a restricted block to a full layer -/

namespace ConductorCutoffs.Restricted
open Finset FreeNumerator FreeNumerator.Conduct Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Proj

variable {X Z M N F D R Y Q K : ℝ} {e : ℕ} {A : Set ℕ} {B : Finset ℕ}
    {κ : Type*} {T : Finset κ} {I J : ℕ → κ → Finset ℕ}
    {z : Data}

def mask (B : Finset ℕ) (q : ℕ) : ℝ := if q ∈ B then 1 else 0

theorem mask_nn (B : Finset ℕ) (q : ℕ) : 0 ≤ mask B q := ite_nonneg zero_le_one le_rfl

/-- B is the set of moduli. A is the possibly infinite set of conductors. -/
def sparse (A : Set ℕ) (B : Finset ℕ) (Q K : ℝ) :=
  bounded B K ∨ ∀ R ∈ bands Q, bounded (retained A Q R) K

theorem expense (p : Logs X Z) (b : Parameters X M N Q F D)
    (hr : R ∈ bands Q) (hb : B ⊆ box Q) (hk : K ≤ Z) (hs : sparse A B Q K)
    {x : ℕ → ℝ} (hd : divNorm N z.β ≤ Z^e * N)
    (he : ∑ f ∈ box R, x f ^ 2 ≤ Z^3 * (N+R^2) * divNorm N z.β) :
    ∑ q ∈ box Q, mask B q * inc (retained A Q R) x q ^ 2 ≤
      Z^(38+e) * Q * factor N R := by
  have hn := b.np
  have hz := p.pos
  have hq := b.qp
  have hp := cover_pos hr
  have hx := b.xp
  have ha : retained A Q R ⊆ box R := filter_subset _ _
  have hu : retained A Q R ⊆ upto (2*X) := by
    intro f hf
    exact (mem_upto (by positivity)).mpr ⟨pos_box (ha hf),
      (mem_filter.mp hf).2.2.trans (by linarith [b.qx])⟩
  have hv : bounded (retained A Q R) K ∨ bounded B K := by
    rcases hs with h|h
    · exact Or.inr h
    · exact Or.inl (h R hr)
  simp only [mask,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hb]
  refine (incidence_norm p hq b.qx hp ha hb hu hk hv x).trans ?_
  have ht := (sum_le_sum_of_subset_of_nonneg ha (f := fun f ↦ x f ^ 2) (fun _ _ _ ↦
    sq_nonneg _)).trans (he.trans (mul_le_mul_of_nonneg_left hd (by positivity)))
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ Z^35*(Q/R))).trans_eq ?_
  rw [factor,pow_add]
  field_simp

theorem mean_block (p : Logs X Z) (b : Parameters X M N Q F D)
    (h : Layer M N Q T I J) (hz : z.Ok M N Q)
    (hr : R ∈ bands Q) (hy : Y ∈ bands Q)
    (hb : B ⊆ box Q) (hk : K ≤ Z) (hs : sparse A B Q K)
    (hd : divNorm N z.β ≤ Z^e * N) :
    squareSum Q (mask B) (familyAt A z F D R Y T I J) ≤
      bound X Q Z (2 * target X N F D + 1/M) (3+(38+e)) := by
  have hr' := cover_pos hr
  have hy' := cover_pos hy
  by_cases hv : valid F D R Y
  · obtain ⟨x,hn,hp,hx⟩ := majorant p b.q (h.input hz b hr)
    refine mean_cost p b hr' hy' zero_le_one ?_
      (expense p b hr hb hk hs hd hx) (rate_one b hr' hy' hv)
    intro q hq
    rw [mul_left_comm _ (mask B q)]
    exact mul_le_mul_of_nonneg_left (to_incidence p (h.chunks hz b.m hq)
      hr'.le hy' (pos_box hq) (le_box b.qp.le hq) b.qx hn (hp q hq) A (z.c q) F D) (mask_nn B q)
  · rw [invalid hr' hy' hv]
    exact bound_nn p b.qp.le (by have := b.goal_pos; have := b.mp; positivity) _

def layerLoss (e : ℕ) := 2+(2+(3+(38+e)))

theorem mean_layer (p : Logs X Z) (b : Parameters X M N Q F D)
    (h : Layer M N Q T I J) (hz : z.Ok M N Q)
    (hb : B ⊆ box Q) (hk : K ≤ Z) (hs : sparse A B Q K)
    (hd : divNorm N z.β ≤ Z^e * N) :
    squareSum Q (mask B) (layer A z F D T I J) ≤
      bound X Q Z (2 * target X N F D + 1/M) (layerLoss e) := by
  have hh := band_card p b.q b.qx
  have ha : 0 ≤ 2 * target X N F D + 1/M := by have := b.goal_pos; have := b.mp; positivity
  have hw : ∀ q ∈ box Q, 0 ≤ mask B q := fun _ _ ↦ mask_nn ..
  refine squareSum_add p b.qp.le hw ha hh
    (fun R q ↦ ∑ Y ∈ bands Q, familyAt A z F D R Y T I J q)
    (fun _ hq ↦ reconstruct (le_box b.qp.le hq) A z F D T I J) ?_
  exact fun R hr ↦ squareSum_add p b.qp.le hw ha hh
    (fun Y ↦ familyAt A z F D R Y T I J) (fun _ _ ↦ rfl)
    (fun _ hy ↦ mean_block p b h hz hr hy hb hk hs hd)

end
end
end ConductorCutoffs.Restricted
