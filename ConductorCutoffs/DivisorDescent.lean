module

public import ConductorCutoffs.PrimaryRemoval

/-! # A mean value inequality for the weighted grid sum

If q is above the grid threshold, its sum is bounded by an
average of the sums at smaller divisors. No grouping by the
size of the prime powers is required.
-/

namespace ConductorCutoffs.Grids
open Finset Real
open scoped ArithmeticFunction.vonMangoldt

@[expose] public section
noncomputable section

variable {a q d : ℕ} {ε U : ℝ} {F : ℕ → ℝ}

theorem div_pos (hd : d ∈ q.divisors) : 0 < q/d :=
  Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)

theorem div_grid (hd : d ∈ q.divisors) :
    (q/d).divisors = q.divisors.filter (fun t ↦ d*t ∣ q) := by
  obtain ⟨hd,hq⟩ := Nat.mem_divisors.mp hd
  have hp := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hd)
    (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hq))
  ext t
  rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors,Nat.dvd_div_iff_mul_dvd hd]
  exact ⟨fun h ↦ ⟨⟨(dvd_mul_left ..).trans h.1,hq⟩,h.1⟩,fun h ↦ ⟨h.2,hp.ne'⟩⟩

theorem swap_grid {M : Type*} [AddCommMonoid M] (q : ℕ) (g : ℕ → ℕ → M) :
    ∑ d ∈ q.divisors, ∑ t ∈ (q/d).divisors, g d t =
      ∑ t ∈ q.divisors, ∑ d ∈ (q/t).divisors, g d t := by
  have he (f : ℕ → ℕ → M) : ∑ d ∈ q.divisors, ∑ t ∈ (q/d).divisors, f d t =
      ∑ d ∈ q.divisors, ∑ t ∈ q.divisors, if d*t ∣ q then f d t else 0 :=
    sum_congr rfl fun d hd ↦ by rw [div_grid hd,sum_filter]
  rw [he g,he (fun t d ↦ g d t),sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by rw [mul_comm]

def load (F : ℕ → ℝ) (a q : ℕ) :=
  ∑ d ∈ q.divisors, F d * discount a (q/d)

theorem convolve (q a : ℕ) (F : ℕ → ℝ) :
    ∑ d ∈ q.divisors, F d * ∑ t ∈ (q/d).divisors, Λ t * discount a (q/d/t) =
      ∑ t ∈ q.divisors, Λ t * load F a (q/t) := by
  simp_rw [load,mul_sum]
  rw [swap_grid q (fun d t ↦ F d * (Λ t * discount a (q/d/t)))]
  exact sum_congr rfl fun t _ ↦ sum_congr rfl fun d _ ↦ by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm d t, mul_left_comm]

theorem log_cost (hx : 1 ≤ 2^a * ε)
    (hbig : U * (q:ℝ)^ε < q) (hd : d ∈ q.divisors) (hu : (d:ℝ) ≤ U) :
    log q ≤ 2^a * log ((q/d:ℕ):ℝ) := by
  have hd0 := Nat.pos_of_mem_divisors hd
  have hq := (Nat.mem_divisors.mp hd).2
  have hqp : (0:ℝ) < q := by positivity
  have hh : (q:ℝ)^ε ≤ ((q/d:ℕ):ℝ) := by
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by positivity),le_div_iff₀ (by positivity),
      mul_comm]
    exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans hbig.le
  have ht := log_le_log (rpow_pos_of_pos hqp ε) hh
  rw [log_rpow hqp] at ht
  exact (le_mul_of_one_le_left (log_nonneg (Nat.one_le_cast.mpr
    (Nat.pos_of_ne_zero hq))) hx).trans (by rw [mul_assoc]; gcongr)

theorem mean_value (ha : 2 ≤ a) (hx : 1 ≤ 2^a * ε)
    (hbig : U * (q:ℝ)^ε < q) (hn : ∀ d ∈ q.divisors, 0 ≤ F d)
    (hu : ∀ d ∈ q.divisors, F d ≠ 0 → (d:ℝ) ≤ U) :
    log q * load F a q ≤ ∑ t ∈ q.divisors, Λ t * load F a (q/t) := by
  rw [← convolve,load,mul_sum]
  refine sum_le_sum fun d hd ↦ ?_
  by_cases he : F d = 0
  · simp [he]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hn d hd)
  exact (mul_le_mul_of_nonneg_right (log_cost hx hbig hd (hu d hd he))
    (discount_nonneg ..)).trans (removal ha (div_pos hd))

end
end
end ConductorCutoffs.Grids
