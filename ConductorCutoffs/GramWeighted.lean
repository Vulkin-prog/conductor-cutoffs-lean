module

public import ConductorCutoffs.GramForm
public import ConductorCutoffs.EulerPrices

/-! # Weighted row estimates and the complementary divisor sum -/

namespace ConductorCutoffs.Gram
open Real Finset Filter
open scoped Matrix.Norms.L2Operator
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Euler Sieve
variable {d j M : ℕ} {s t : Finset ℕ} {w : ℕ → ℝ} {C : ℝ}

def slice (s : Finset ℕ) (j : ℕ) := s.filter (j ∣ ·)

theorem slice_pos (hs : Range s M) (h : d ∈ slice s j) : 0 < d/j := by
  obtain ⟨hl,hu⟩ := mem_filter.mp h
  exact Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hu) (hs d hl).1

theorem entry_le (_hd : 0 < d) (hj : 0 < j) (h : j ∣ d) :
    (entry j d)^2 ≤ 1/(↑(d/j):ℝ) := by
  have hp := (Nat.cast_pos (α := ℝ)).mpr hj
  rw [entry,ite_eq_left h,div_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (Nat.cast_nonneg _),
    Nat.cast_div h hp.ne',one_div,inv_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.totient_le j) (Nat.cast_nonneg _)

theorem row_slice (s : Finset ℕ) (x : ℕ → ℝ) (j : ℕ) :
    row s x j = ∑ d ∈ slice s j, x d * entry j d := by
  simp [row,entry,slice,sum_filter,mul_ite]
  exact sum_congr rfl fun d _ ↦ by split <;> simp_all

theorem row_estimate (hs : Range s M) (hw : Tilt w) (hj : 0 < j) (x : ℕ → ℝ) :
    row s x j ^ 2 ≤
      (∑ d ∈ slice s j, w (d/j)/(↑(d/j):ℝ)) *
      ∑ d ∈ slice s j, x d ^ 2 * (w (d/j))⁻¹ := by
  let f (d : ℕ) := entry j d * √(w (d/j))
  let g (d : ℕ) := x d / √(w (d/j))
  have hr : row s x j = ∑ d ∈ slice s j, f d * g d := by
    rw [row_slice]
    refine sum_congr rfl fun d hd ↦ ?_
    have hp := sqrt_pos_of_pos (hw.pos (slice_pos hs hd))
    unfold f g
    field_simp
  have hg : (∑ d ∈ slice s j, g d ^ 2) =
      ∑ d ∈ slice s j, x d ^ 2 * (w (d/j))⁻¹ := by
    refine sum_congr rfl fun d hd ↦ ?_
    unfold g
    rw [div_pow,sq_sqrt (hw.pos (slice_pos hs hd)).le,div_eq_mul_inv]
  rw [hr,← hg]
  refine (sum_mul_sq_le_sq_mul_sq _ f g).trans (mul_le_mul_of_nonneg_right
    (sum_le_sum fun d hd ↦ ?_) (sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hp := hw.pos (slice_pos hs hd)
  unfold f
  rw [mul_pow,sq_sqrt hp.le]
  obtain ⟨hl,hu⟩ := mem_filter.mp hd
  exact (mul_le_mul_of_nonneg_right (entry_le (hs d hl).1 hj hu) hp.le).trans_eq (by ring)

theorem cost_bound (hw : Tilt w) (ht : ∀ a ∈ t, 0 < a)
    (hin : ∀ d ∈ slice s j, d/j ∈ t) :
    (∑ d ∈ slice s j, w (d/j)/(↑(d/j):ℝ)) ≤ ∑ a ∈ t, w a / a := by
  let f : ℕ → ℕ := fun d ↦ d/j
  have h : Set.InjOn f (↑(slice s j)) := by
    intro a ha b hb he
    have hu := congrArg (· * j) he
    simpa only [f,Nat.div_mul_cancel (mem_filter.mp ha).2,
      Nat.div_mul_cancel (mem_filter.mp hb).2] using hu
  have hsub : (slice s j).image f ⊆ t :=
    image_subset_iff.mpr hin
  rw [← sum_image (f := fun a ↦ w a / a) h]
  exact sum_le_sum_of_subset_of_nonneg hsub
    fun a ha _ ↦ div_nonneg (hw.pos (ht a ha)).le (Nat.cast_nonneg _)

theorem divisor_sum (hs : Range s M) (w x : ℕ → ℝ) :
    (∑ j ∈ Ioc 0 M, ∑ d ∈ slice s j, x d ^ 2 * (w (d/j))⁻¹) =
      ∑ d ∈ s, x d ^ 2 * J w d := by
  simp_rw [slice,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun d hd ↦ ?_
  have h : (Ioc 0 M).filter (· ∣ d) = d.divisors := by
    ext j
    rw [mem_filter,mem_Ioc,Nat.mem_divisors]
    obtain ⟨hp,hu⟩ := hs d hd
    exact ⟨fun h ↦ ⟨h.2,hp.ne'⟩,fun h ↦
      ⟨⟨Nat.pos_of_dvd_of_pos h.1 hp,(Nat.le_of_dvd hp h.1).trans hu⟩,h.1⟩⟩
  rw [← sum_filter,h,← mul_sum,J,divisors,Nat.sum_div_divisors d (fun m ↦ (w m)⁻¹)]

theorem weighted (hs : Range s M) (hw : Tilt w) (ht : ∀ a ∈ t, 0 < a)
    (hin : ∀ j ∈ Ioc 0 M, ∀ d ∈ slice s j, d/j ∈ t) (x : ℕ → ℝ) :
    form s x ≤ (∑ a ∈ t, w a / a) * ∑ d ∈ s, x d ^ 2 * J w d := by
  rw [gram_sq hs,← divisor_sum hs,Finset.mul_sum]
  refine sum_le_sum fun j hj ↦ (row_estimate hs hw (mem_Ioc.mp hj).1 x).trans ?_
  exact mul_le_mul_of_nonneg_right (cost_bound hw ht (hin j hj)) (sum_nonneg
    fun d hd ↦ mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hw.pos (slice_pos hs hd)).le))

end
end
end ConductorCutoffs.Gram
