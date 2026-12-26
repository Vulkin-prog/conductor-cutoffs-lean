module

public import ConductorCutoffs.PrimitiveGrids

/-! # The divisor-weighted primitive sieve in Lemma 3.2

An explicit logarithmic loss follows from the power budget argument.
The smaller divisor exponent gives exponent 2^k in the harmonic moment.
-/

namespace ConductorCutoffs
open Finset FreeNumerator FreeNumerator.Conduct Real

@[expose] public section
noncomputable section

namespace Sieve
variable {R N : ℝ} {k d f : ℕ}

theorem scale_small (hr : 0 < R) (hk : 0 < k)
    (hn : N ≤ R ^ (2 - (k:ℝ)⁻¹ : ℝ)) (hd : (d:ℝ)^k ≤ 2*R) :
    N*d ≤ 2*R^2 := by
  have hk' : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr hk
  have h1 : (d:ℝ) ≤ (2*R) ^ (k:ℝ)⁻¹ := by
    rw [le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity),rpow_natCast]
    exact hd
  rw [mul_rpow (by norm_num) hr.le] at h1
  have h2 : (2:ℝ)^(k:ℝ)⁻¹ ≤ 2 := (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (inv_le_one_of_one_le₀ hk')).trans_eq (rpow_one _)
  refine (mul_le_mul hn (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity)))
    (Nat.cast_nonneg _) (by positivity)).trans ?_
  rw [mul_left_comm,← rpow_add hr,sub_add_cancel]
  exact le_of_eq (by norm_cast)

def smallRange (N R : ℝ) :=
  (Icc 1 ⌊2*R⌋₊).filter fun d : ℕ ↦ N*d ≤ 2*R^2

theorem little_subset (hr : 0 < R) (hk : 0 < k)
    (hn : N ≤ R ^ (2 - (k:ℝ)⁻¹ : ℝ)) (hf : f ∈ box R) :
    little f k ⊆ (smallRange N R).filter (· ∣ f) := by
  intro d hd
  obtain ⟨hd,hk'⟩ := mem_filter.mp hd
  have h := le_box hr.le hf
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
    (Nat.divisor_le hd).trans (Nat.le_floor h)⟩,scale_small hr hk hn
      ((by exact_mod_cast hk' : (d:ℝ)^k ≤ f).trans h)⟩, Nat.dvd_of_mem_divisors hd⟩

theorem small_grid (hr : 0 ≤ R) (hn : 1 ≤ 2*N) (hd : d ∈ smallRange N R)
    (β : ℕ → ℂ) :
    ∑ f ∈ box R with d ∣ f, primitiveSq β (box N) f ≤
      (128*R^2/d) * l2 (box N) β ^ 2 := by
  obtain ⟨hd,hh⟩ := mem_filter.mp hd
  have h : 0 < d := (mem_Icc.mp hd).1
  refine (primitive_grid hr hn h β).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have h' : (0:ℝ) < d := by positivity
  field_simp
  nlinarith

theorem reindex_weight (S : Finset ℕ) (g v : ℕ → ℝ) :
    ∑ f ∈ box R, (∑ d ∈ S with d ∣ f, v d) * g f =
      ∑ d ∈ S, v d * ∑ f ∈ box R with d ∣ f, g f := by
  simp only [sum_filter,sum_mul,mul_sum,ite_mul,mul_ite,mul_zero,zero_mul]
  rw [sum_comm]

def tauPrice (k : ℕ) (R : ℝ) :=
  2 ^ (k-1) * (1 + log ⌊2*R⌋₊)^(2^k : ℕ) * (128*R^2)

/-- The primitive estimate with divisor weight, before the induced-character step. -/
theorem primitive_tau (hr : 0 < R) (hk : 0 < k) (hn : 1 ≤ 2*N)
    (hn' : N ≤ R ^ (2 - (k:ℝ)⁻¹ : ℝ)) :
    PrimitiveBound N R (tauPrice k R) divisorCount := by
  intro β
  let g := primitiveSq β (box N)
  let v (d : ℕ) := divisorCount d ^ k
  let S := smallRange N R
  let C := (128*R^2) * l2 (box N) β ^ 2
  have hC : 0 ≤ C := by unfold C; positivity
  have hw (d : ℕ) : 0 ≤ v d := pow_nonneg (divisorCount_nn _) _
  calc
    _ ≤ ∑ f ∈ box R, (2^(k-1) * ∑ d ∈ S with d ∣ f, v d) * g f := by
      refine sum_le_sum fun f hf ↦ mul_le_mul_of_nonneg_right
        ((little_divisor_strong (pos_box hf) hk).trans
          (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (little_subset hr hk hn' hf)
            (fun _ _ _ ↦ hw _)) (by positivity))) (prim_nn ..)
    _ = 2^(k-1) * ∑ d ∈ S, v d * ∑ f ∈ box R with d ∣ f, g f := by
      rw [← reindex_weight,mul_sum]
      exact sum_congr rfl fun _ _ ↦ mul_assoc ..
    _ ≤ 2^(k-1) * ∑ d ∈ S, harmonicTerm k d * C := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun d hd ↦
        (mul_le_mul_of_nonneg_left (small_grid hr.le hn hd β) (hw d)).trans ?_)
          (by positivity)
      exact le_of_eq (by unfold v C harmonicTerm; ring)
    _ ≤ _ := by
      rw [← sum_mul, tauPrice, mul_assoc (2^(k-1) * _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦
          harmonicTerm_nn ..)).trans (harmonic_moment ..)) hC) (by positivity)

end Sieve
end
end
end ConductorCutoffs
