module

public import ConductorCutoffs.RestrictedMean

/-! # Reconstructing the restricted numerator on a monotone domain -/

namespace ConductorCutoffs.Restricted
open Finset FreeNumerator FreeNumerator.Conduct Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open FreeNumerator.Mesh FreeNumerator.Tree Layers

variable {X Z M N F D Q K : ℝ} {e i : ℕ} {A : Set ℕ} {B : Finset ℕ}
    {z : Data} {u : Region}

def run (A : Set ℕ) (z : Data) (u : Region) (F D : ℝ) (q : ℕ) :=
  domain z.β (u.I q) (u.J q) (u.h q)
    (fun m n ↦ z.α q m * numerator A q (z.c q) F D m n)

def start (A : Set ℕ) (M : ℝ) (z : Data) (u : Region) (F D : ℝ) :=
  Restricted.layer A z F D {0} (fun q (_ : ℕ) ↦ baseI M (u.I q) (u.h q))
    (fun q _ ↦ u.J q)

def pieceAt (A : Set ℕ) (M : ℝ) (z : Data) (u : Region) (F D : ℝ) (j : ℕ) :=
  Restricted.layer A z F D (axis j) (fun q ↦ stepI M (u.I q) (u.h q) j)
    (fun q ↦ stepJ M (u.J q) j)

def cells (A : Set ℕ) (M : ℝ) (z : Data) (u : Region) (F D : ℝ) (i : ℕ) :=
  Restricted.layer A z F D (axis i) (fun q ↦ lastI M (u.I q) (u.J q) (u.h q) i)
    (fun q ↦ bandJ M (u.J q) i)

def piecewise (A : Set ℕ) (M : ℝ) (z : Data) (u : Region) (F D : ℝ) (i j : ℕ) :=
  if j < i then pieceAt A M z u F D j
  else if j = i then start A M z u F D else cells A M z u F D i

theorem decompose (hm : 0 ≤ M) (hi : M ≤ (2:ℝ)^i)
    (hu : Region.Ok u M N Q) {q : ℕ} (hq : q ∈ box Q) (A : Set ℕ) (z : Data) (F D : ℝ) :
    run A z u F D q = ∑ j ∈ range (i+2), piecewise A M z u F D i j q := by
  have he : ∑ j ∈ range i, piecewise A M z u F D i j q =
      ∑ j ∈ range i, pieceAt A M z u F D j q := sum_congr rfl fun _ hj ↦
    by rw [piecewise,ite_eq_left (mem_range.mp hj)]
  rw [sum_range_succ,sum_range_succ,he]
  have h1 : piecewise A M z u F D i i = start A M z u F D := by simp [piecewise]
  have h2 : piecewise A M z u F D i (i+1) = cells A M z u F D i := by simp [piecewise]
  rw [h1,h2,add_comm _ (start ..),run,split_domain hm (hu.second q hq) _ _ _ _ i]
  simp only [start,pieceAt,cells,Restricted.layer,applyLayer,sum_singleton,
    Mesh.layer,Mesh.step,Mesh.fringe,last_piece hi]

theorem mean_region (p : Logs X Z) (b : Parameters X M N Q F D)
    (hz : z.Ok M N Q) (hu : u.Ok M N Q)
    (hb : B ⊆ box Q) (hk : K ≤ Z) (hs : sparse A B Q K)
    (hd : divNorm N z.β ≤ Z^e * N) :
    squareSum Q (mask B) (run A z u F D) ≤
      bound X Q Z (2 * target X N F D + 1/M) (2+layerLoss e) := by
  obtain ⟨i,hi,hl⟩ := tree_height b.m b.mx
  have hc : ((range (i+2)).card:ℝ) ≤ Z := by
    rw [card_range,Nat.cast_add,Nat.cast_ofNat]
    linarith [p.log,p.one]
  have ha : 0 ≤ 2 * target X N F D + 1/M := by have := b.goal_pos; have := b.mp; positivity
  refine squareSum_add p b.qp.le (fun _ _ ↦ mask_nn ..) ha hc (piecewise A M z u F D i)
    (fun _ hq ↦ decompose b.mp.le hi hu hq A z F D) ?_
  intro l _
  rw [piecewise]
  split
  · exact mean_layer p b (middle hu b.mp.le l) hz hb hk hs hd
  split
  · exact mean_layer p b (base hu) hz hb hk hs hd
  · exact mean_layer p b (last hu b.mp.le i) hz hb hk hs hd

theorem normalize (b : Parameters X M N Q F D) (hb : B ⊆ box Q) (A : Set ℕ)
    (z : Data) (u : Region) :
    Q/X^2 * (∑ q ∈ B, ‖Tsum A z u F D q‖^2) ≤
      squareSum Q (mask B) (run A z u F D) / (Q * X^2) := by
  have hq := b.qp
  have hx := b.xp
  simp only [squareSum,mask,ite_mul,one_mul,zero_mul,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr hb]
  rw [mul_sum,sum_div]
  refine sum_le_sum fun q h ↦ ?_
  have hp := pos_box (hb h)
  have he := ((mem_box hq.le).mp (hb h)).1
  change _ * ‖run A z u F D q / (q:ℂ)‖^2 ≤ _
  rw [norm_div,Complex.norm_natCast,div_pow]
  field_simp
  have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.le he.le 2)
    (sq_nonneg ‖run A z u F D q‖)
  linarith

end
end
end ConductorCutoffs.Restricted
