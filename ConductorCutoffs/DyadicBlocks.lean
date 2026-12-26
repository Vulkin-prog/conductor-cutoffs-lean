module

public import ConductorCutoffs.Projection
public import ConductorCutoffs.GridCover
public import ConductorCutoffs.InductionSieve

/-! # Exact partition by the conductor and the reduced denominator -/

namespace ConductorCutoffs.Proj
open Finset FreeNumerator FreeNumerator.Conduct PrimeVariance
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {Q R Y X Z F D : ℝ} {a q k n c : ℕ}

def bands (Q : ℝ) := cover 1 (2*Q)

theorem band_bounds (hr : R ∈ bands Q) : 1/2 ≤ R ∧ R ≤ 2*Q :=
  ⟨by linarith [(mem_filter.mp hr).2.1],(mem_filter.mp hr).2.2.le⟩

theorem band_card (p : Logs X Z) (hq : 1 ≤ Q) (hx : Q ≤ X) :
    ((bands Q).card:ℝ) ≤ Z := p.cover_size 1 (by linarith) (by linarith)

theorem band_gap (hr : R ∈ bands Q) (hy : Y ∈ bands Q) (hh : R < Y) :
    2*R ≤ Y := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hr).1
  obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
  have he : i < j := lt_of_not_ge fun h ↦ hh.not_ge (div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) h) (by norm_num))
  have hl := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show i+1 ≤ j from he)
  rw [pow_succ'] at hl
  linarith

theorem band_unique (hr : R ∈ bands Q) (hy : Y ∈ bands Q)
    (ha : a ∈ box R) (hb : a ∈ box Y) : R = Y := by
  have ha' := (mem_box (cover_pos hr).le).mp ha
  have hb' := (mem_box (cover_pos hy).le).mp hb
  exact le_antisymm (le_of_not_gt fun h ↦ ha'.1.not_ge (hb'.2.trans (band_gap hy hr h)))
    (le_of_not_gt fun h ↦ hb'.1.not_ge (ha'.2.trans (band_gap hr hy h)))

theorem bands_sum {ι : Type*} {M : Type*} [AddCommMonoid M] (S : Finset ι)
    (f : ι → M) (e : ι → ℕ) (he : ∀ i ∈ S, 0 < e i ∧ (e i:ℝ) ≤ 2*Q) :
    ∑ R ∈ bands Q, ∑ i ∈ S with e i ∈ box R, f i = ∑ i ∈ S, f i := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  have h := he i hi
  obtain ⟨R,hr,ha⟩ := cover_mem h.1 (Nat.one_le_cast.mpr h.1) h.2
  change R ∈ bands Q at hr
  rw [sum_eq_single_of_mem R hr, ite_eq_left ha]
  exact fun y hy hne ↦ ite_eq_right (fun hb ↦ hne (band_unique hy hr hb ha))

def keys (Y : ℝ) (q : ℕ) := (range q).filter fun k ↦ denom q k ∈ box Y

def valid (F D R Y : ℝ) := min F D < 2*Y ∧ R ≤ max F D ∧ R ≤ 2*Y

theorem valid_of_coeff [NeZero q] (hr : 0 < R) (hy : 0 < Y) (hk : k ∈ keys Y q)
    {χ : DC q} (hχ : χ ∈ pool (box R) q) (h : coeff q c F D n k χ ≠ 0) : valid F D R Y := by
  have hl := support (right_ne_zero_of_mul h)
  have he := sign_support hl (den_pos (NeZero.pos _) _)
    (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  have h1 := ((mem_box hr.le).mp (mem_pool.mp hχ)).1
  have h2 := le_box hy.le (mem_filter.mp hk).2
  exact ⟨he.1.trans_le h2,h1.le.trans he.2,h1.le.trans
    ((Nat.cast_le.mpr (Nat.le_of_dvd (den_pos (NeZero.pos _) _) hl)).trans h2)⟩

def element (q c : ℕ) (F D R Y : ℝ) (m n : ℕ) :=
  ∑ k ∈ keys Y q, conj (ray q k m) *
    ∑ χ ∈ pool (box R) q, coeff q c F D n k χ

theorem element_zero [NeZero q] (hr : 0 < R) (hy : 0 < Y) (h : ¬valid F D R Y)
    (m n c : ℕ) : element q c F D R Y m n = 0 := by
  apply sum_eq_zero
  intro k hk
  exact mul_eq_zero_of_right _ (sum_eq_zero fun _ hχ ↦
    by_contra fun hh ↦ h (valid_of_coeff hr hy hk hχ hh))

theorem partition [NeZero q] (hq : (q:ℝ) ≤ 2*Q) (hc : c.Coprime q)
    (F D : ℝ) (m n : ℕ) :
    ∑ R ∈ bands Q, ∑ Y ∈ bands Q, element q c F D R Y m n =
      (q:ℂ)*(chiDelta F q c (m*n) - upper D q c m n) := by
  have hk (k : ℕ) (_ : k ∈ range q) : 0 < denom q k ∧ (denom q k:ℝ) ≤ 2*Q :=
    ⟨den_pos (NeZero.pos _) _,(Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos _)
      (den_dvd ..))).trans hq⟩
  have ht (χ : DC q) (_ : χ ∈ univ) :
      0 < χ.conductor ∧ (χ.conductor:ℝ) ≤ 2*Q :=
    ⟨Nat.pos_of_ne_zero χ.conductor_ne_zero,
      (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos _) χ.conductor_dvd_level)).trans hq⟩
  rw [expansion hc]
  simp only [element,keys,bands_sum _ _ _ hk]
  rw [sum_comm]
  exact sum_congr rfl fun k _ ↦ by
    rw [← mul_sum,show (∑ R ∈ bands Q, ∑ χ ∈ pool (box R) q, coeff q c F D n k χ) =
      ∑ χ : DC q, coeff q c F D n k χ from bands_sum _ _ _ ht]

end
end
end ConductorCutoffs.Proj
