module

public import ConductorCutoffs.ProjectionEnergy

/-! # The weighted dyadic block estimate of §3 -/

namespace ConductorCutoffs.Proj
open Finset FreeNumerator FreeNumerator.Conduct
open scoped Classical

@[expose] public section
noncomputable section

variable {Q R Y F D X Z : ℝ} {q d f : ℕ} {κ : Type*} {W : ℕ → ℝ}

def charge (W : ℕ → ℝ) (s : ℕ) := ∑ h ∈ s.divisors, W h

theorem denom_charge (hq : 0 < q) (hw : ∀ s ∈ q.divisors, 0 < W s)
    (hf : f ∣ q) (Y : ℝ) :
    ∑ d ∈ q.divisors with d ∈ box Y ∧ f ∣ d, W (q/d) ≤ charge W (q/f) := by
  let S := q.divisors.filter fun d ↦ d ∈ box Y ∧ f ∣ d
  have hh (d) (hd : d ∈ S) : q/(q/d) = d :=
    Nat.div_div_self (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1) hq.ne'
  have hu := Nat.divisors_subset_of_dvd hq.ne' (Nat.div_dvd_of_dvd hf)
  refine sum_le_sum_of_injOn (fun d ↦ q/d)
    (fun d hd e he h ↦ (hh d hd).symm.trans ((congrArg (q / ·) h).trans (hh e he)))
    (image_subset_iff.mpr fun d hd ↦ ?_) (fun _ _ ↦ le_rfl) (fun _ hh _ ↦ (hw _ (hu hh)).le)
  obtain ⟨hd,_,hf'⟩ := mem_filter.mp hd
  exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_div_left (Nat.dvd_of_mem_divisors hd) hf',
    (Grids.div_pos (Nat.mem_divisors.mpr ⟨hf,hq.ne'⟩)).ne'⟩

theorem sum_charge (hq : 0 < q) (hw : ∀ s ∈ q.divisors, 0 < W s) (R Y : ℝ)
    (g : ℕ → ℝ) (hg : ∀ f, 0 ≤ g f) :
    ∑ d ∈ q.divisors with d ∈ box Y, W (q/d) * ∑ f ∈ allowed R q d, g f ≤
      ∑ f ∈ box R with f ∣ q, charge W (q/f) * g f := by
  have he (d : ℕ) : allowed R q d = ((box R).filter (· ∣ q)).filter (· ∣ d) :=
    (filter_filter ..).symm
  have hh (d : ℕ) : W (q/d) * ∑ f ∈ allowed R q d, g f =
      ∑ f ∈ box R with f ∣ q, if f ∣ d then W (q/d) * g f else 0 := by
    rw [he,sum_filter (fun f ↦ f ∣ d),mul_sum]
    simp only [mul_ite,mul_zero]
  simp_rw [hh]
  rw [sum_comm]
  refine sum_le_sum fun f hf ↦ ?_
  rw [← sum_filter,filter_filter,← sum_mul]
  exact mul_le_mul_of_nonneg_right (denom_charge hq hw (mem_filter.mp hf).2 Y) (hg f)

def B (q : ℕ) (R : ℝ) (H w : ℕ → ℝ) (β : ℕ → ℂ) (T : Finset κ)
    (I : κ → Finset ℕ) :=
  ∑ f ∈ box R with f ∣ q, w f * (H (q/f) * packet q β T I f)

theorem second_le [NeZero q] (p : Logs X Z) (hr : 0 ≤ R) (hy : 0 < Y)
    (hq : (q:ℝ) ≤ 2*X) (hw : ∀ s ∈ q.divisors, 0 < W s)
    (c : ℕ) (F D : ℝ) (β : ℕ → ℂ) (T : Finset κ) (I : κ → Finset ℕ) :
    second q c F D R Y W β T I ≤
      2*Z^2*(R/Y) * B q R (charge W) (fun _ ↦ 1) β T I := by
  have hp := NeZero.pos q
  rw [second,group_keys hp,B]
  simp only [one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_charge hp hw R Y _ (packet_nonneg q β T I)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun d hd ↦ ?_
  obtain ⟨hd,hh⟩ := mem_filter.mp hd
  rw [mul_left_comm _ (W _)]
  exact mul_le_mul_of_nonneg_left (second_at p hr hy hd hh
    ((Nat.cast_le.mpr (Nat.divisor_le hd)).trans hq) c F D β T I)
      (hw _ (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd),hp.ne'⟩)).le

theorem first_nn (hq : 0 < q) (hw : ∀ s ∈ q.divisors, 0 < W s)
    (Y : ℝ) (α : ℕ → ℂ) (T : Finset κ) (J : κ → Finset ℕ) :
    0 ≤ Grids.A q Y W α T J :=
  sum_nonneg fun _ hd ↦ mul_nonneg (inv_nonneg.mpr (hw _ (Nat.mem_divisors.mpr
    ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1),hq.ne'⟩)).le)
      (Grids.block_nn ..)

/-- Equation (block), with the Fourier normalization moved to the left. -/
theorem estimate (p : Logs X Z) (hr : 0 ≤ R) (hy : 0 < Y)
    (hp : 0 < q) (hq : (q:ℝ) ≤ 2*X) (hw : ∀ s ∈ q.divisors, 0 < W s)
    (c : ℕ) (F D : ℝ) (α β : ℕ → ℂ) (T : Finset κ) (I J : κ → Finset ℕ) :
    ‖block q c F D R Y α β T I J‖^2 ≤
      Grids.A q Y W α T J * (2*Z^2*(R/Y) * B q R (charge W) (fun _ ↦ 1) β T I) := by
  let : NeZero q := ⟨hp.ne'⟩
  exact (block_cauchy hp hw ..).trans (mul_le_mul_of_nonneg_left
    (second_le p hr hy hq hw ..) (first_nn hp hw ..))

end
end
end ConductorCutoffs.Proj
