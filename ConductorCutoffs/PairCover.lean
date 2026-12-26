module

public import ConductorCutoffs.OneCenter
public import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The common-neighbor cover in §9

Reduce the two ratios separately. Dividing their numerators by their
gcd, and doing the same for the denominators, directly produces the
two ordered factorizations of the ratio of the centers.
-/

namespace ConductorCutoffs
open Finset

@[expose] public section
noncomputable section

/-- All two-factor splittings with both factors at most `K`. -/
def factors (K : ℝ) (A : ℕ) :=
  A.divisorsAntidiagonal.filter fun p ↦ (p.1 : ℝ) ≤ K ∧ (p.2 : ℝ) ≤ K

def side (K : ℝ) (a b : ℕ) := K / (max a b : ℕ)

def InRectangle (t : ℚ) (L R : ℝ) (v : ℚ) : Prop :=
  ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (m : ℝ) ≤ L ∧ (n : ℝ) ≤ R ∧ gridPoint t m n = v

variable {K : ℝ} {a b c d h s A : ℕ} {u v w : ℚ}

theorem mem_factors {p : ℕ × ℕ} :
    p ∈ factors K A ↔ (p.1 * p.2 = A ∧ A ≠ 0) ∧ (p.1 : ℝ) ≤ K ∧ (p.2 : ℝ) ≤ K := by
  rw [factors, mem_filter, Nat.mem_divisorsAntidiagonal]

theorem factors_pos {p : ℕ × ℕ} (hp : p ∈ factors K A) : 0 < p.1 ∧ 0 < p.2 := by
  obtain ⟨⟨he,hA⟩,_⟩ := mem_factors.mp hp
  have hh : 0 < p.1 * p.2 := he.symm ▸ (Nat.pos_of_ne_zero hA)
  exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul hh.ne'), Nat.pos_of_ne_zero (right_ne_zero_of_mul hh.ne')⟩

theorem side_nonneg (hK : 0 ≤ K) (a b : ℕ) : 0 ≤ side K a b := by
  unfold side
  positivity

theorem split_gcd {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ a b h : ℕ, 0 < a ∧ 0 < b ∧ 0 < h ∧ m = a * h ∧ n = b * h ∧ a.Coprime b := by
  have hd := Nat.gcd_pos_of_pos_left n hm
  exact ⟨_, _, m.gcd n, Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)) hd,
    Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right m n)) hd, hd,
    (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm,
    (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm, Nat.coprime_div_gcd_div_gcd hd⟩

private theorem pair_arithmetic (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hh : 0 < h) (hs : 0 < s)
    (hn : topPart v w = a * h) (hn' : topPart v u = b * h)
    (he : topPart u v = c * s) (he' : topPart w v = d * s)
    (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d) :
    topPart u w = a*c ∧ topPart w u = b*d ∧ gridPoint (gridPoint u b c) h s = v := by
  have had := top_coprime hv hw
  have hbc := top_coprime hv hu
  rw [hn, he'] at had
  rw [hn', he] at hbc
  have had' : a.Coprime d := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp had).1).1
  have hcb : c.Coprime b := ((Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hbc).1).1).symm
  have hcop := (hab.mul_right had').mul_left (hcb.mul_right hcd)
  have heq : u/w = (↑(a*c : ℕ) : ℚ) / ↑(b*d : ℕ) := by
    rw [← div_div_div_cancel_left₀ w u hv.ne', ← top_ratio hv hw, ← top_ratio hv hu,
      hn, hn', he, he']
    push_cast
    field_simp
  obtain ⟨h1,h2⟩ := parts_unique (by positivity) (by positivity) hcop heq
  refine ⟨h1,h2,?_⟩
  have hu' := top_ratio hv hu
  rw [hn', he] at hu'
  rw [← (div_eq_iff_mul_eq hu.ne').mp hu'.symm]
  unfold gridPoint
  push_cast
  field_simp

private theorem two_sides (ha : 0 < a) (hh : 0 < h)
    (ha' : (↑(a*h : ℕ) : ℝ) ≤ K) (hb' : (↑(b*h : ℕ) : ℝ) ≤ K) :
    (a : ℝ) ≤ K ∧ (b : ℝ) ≤ K ∧ (h : ℝ) ≤ side K a b := by
  have hp : (1 : ℝ) ≤ h := by exact_mod_cast hh
  push_cast at ha' hb'
  refine ⟨(le_mul_of_one_le_right (Nat.cast_nonneg _) hp).trans ha',
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hp).trans hb', ?_⟩
  have hm : 0 < (max a b : ℕ) := ha.trans_le (le_max_left _ _)
  rw [side, le_div_iff₀ (by positivity), mul_comm, Nat.cast_max, max_mul_of_nonneg _ _ (by positivity)]
  exact max_le ha' hb'

/-- The box (pair-box), with the center written as `u*b/c`. -/
theorem pair_cover (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h1 : (height v u : ℝ) ≤ K) (h2 : (height v w : ℝ) ≤ K) :
    ∃ p ∈ factors K (topPart u w), ∃ q ∈ factors K (topPart w u),
      InRectangle (gridPoint u q.1 p.2) (side K p.1 q.1) (side K p.2 q.2) v := by
  obtain ⟨a,b,h,ha,hb,hh,hn,hn',hab⟩ := split_gcd (top_pos hv hw) (top_pos hv hu)
  obtain ⟨c,d,s,hc,hd,hs,he,he',hcd⟩ := split_gcd (top_pos hu hv) (top_pos hw hv)
  obtain ⟨he1,he2,hv'⟩ := pair_arithmetic hu hv hw ha hb hc hd hh hs hn hn' he he' hab hcd
  rw [height, hn', he, Nat.cast_max, max_le_iff] at h1
  rw [height, hn, he', Nat.cast_max, max_le_iff] at h2
  obtain ⟨ha',hb',hL⟩ := two_sides ha hh h2.1 h1.1
  obtain ⟨hc',hd',hR⟩ := two_sides hc hs h1.2 h2.2
  exact ⟨(a,c), mem_factors.mpr ⟨⟨he1.symm,(top_pos hu hw).ne'⟩,ha',hc'⟩,
    (b,d), mem_factors.mpr ⟨⟨he2.symm,(top_pos hw hu).ne'⟩,hb',hd'⟩,h,s,hh,hs,hL,hR,hv'⟩

end
end
end ConductorCutoffs
