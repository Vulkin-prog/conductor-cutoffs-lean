module

public import ConductorCutoffs.BlockForm

/-! # Weighted Cauchy–Schwarz and the exact first energy of a block -/

namespace ConductorCutoffs.Proj
open Finset FreeNumerator FreeNumerator.Conduct Real
open scoped Classical

@[expose] public section
noncomputable section

variable {Q R Y F D : ℝ} {q k d c : ℕ} {κ : Type*} {W : ℕ → ℝ}

theorem cauchy {ι : Type*} (T : Finset ι) (V : ι → ℝ) (f g : ι → ℂ)
    (hV : ∀ i ∈ T, 0 < V i) :
    ‖∑ i ∈ T, f i * g i‖^2 ≤
      (∑ i ∈ T, (V i)⁻¹ * ‖f i‖^2) * ∑ i ∈ T, V i * ‖g i‖^2 := by
  let a i := (√(V i))⁻¹ * ‖f i‖
  let b i := √(V i) * ‖g i‖
  have he (i) (hi : i ∈ T) : ‖f i * g i‖ = a i * b i := by
    unfold a b
    rw [norm_mul,mul_mul_mul_comm,inv_mul_cancel₀ (sqrt_pos_of_pos (hV i hi)).ne',one_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
  rw [sum_congr rfl he]
  refine (sum_mul_sq_le_sq_mul_sq T a b).trans_eq (congrArg₂ (· * ·)
    (sum_congr rfl fun i hi ↦ ?_) (sum_congr rfl fun i hi ↦ ?_))
  · unfold a
    rw [mul_pow,inv_pow,sq_sqrt (hV i hi).le]
  · unfold b
    rw [mul_pow,sq_sqrt (hV i hi).le]

theorem group_keys (hq : 0 < q) (Y : ℝ) (W : ℕ → ℝ) (f : ℕ → ℝ) :
    ∑ k ∈ keys Y q, W (q/denom q k) * f k =
      ∑ d ∈ q.divisors with d ∈ box Y, W (q/d) *
        ∑ k ∈ range q with denom q k = d, f k := by
  have he (k : ℕ) : denom q k ∈ q.divisors := Nat.mem_divisors.mpr ⟨den_dvd ..,hq.ne'⟩
  have hh : keys Y q =
      (range q).filter (fun k ↦ denom q k ∈ q.divisors.filter (· ∈ box Y)) := by
    ext k
    simp [keys,he]
  rw [hh,← sum_blocks]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ h ↦ by rw [(mem_filter.mp h).2]

theorem first_at (hd : d ∈ q.divisors) (α : ℕ → ℂ) (T : Finset κ)
    (J : κ → Finset ℕ) :
    ∑ k ∈ range q with denom q k = d, ∑ i ∈ T, ‖U q α (J i) k‖^2 =
      Grids.block α T J d := by
  have hq := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
  rw [slice hd,Grids.block]
  refine sum_congr rfl fun b hb ↦ ?_
  obtain ⟨_,h1,h2⟩ := of_lift hd hb
  simp only [U,num_frac hq (liftNum q d b),h1,h2]

def second (q c : ℕ) (F D R Y : ℝ) (W : ℕ → ℝ) (β : ℕ → ℂ)
    (T : Finset κ) (I : κ → Finset ℕ) :=
  ∑ k ∈ keys Y q, W (q/denom q k) * ∑ i ∈ T, ‖V q c F D R β (I i) k‖^2

theorem block_cauchy (hq : 0 < q) (hw : ∀ d ∈ q.divisors, 0 < W d)
    (c : ℕ) (F D R Y : ℝ) (α β : ℕ → ℂ) (T : Finset κ) (I J : κ → Finset ℕ) :
    ‖block q c F D R Y α β T I J‖^2 ≤
      Grids.A q Y W α T J * second q c F D R Y W β T I := by
  have he : ∑ k ∈ keys Y q, (W (q/denom q k))⁻¹ * ∑ i ∈ T, ‖U q α (J i) k‖^2 =
      Grids.A q Y W α T J := by
    rw [group_keys hq Y (fun d ↦ (W d)⁻¹)]
    exact sum_congr rfl fun _ hd ↦ by rw [first_at (mem_filter.mp hd).1]
  rw [block_eq,← he,second]
  have hw' (x : ℕ × κ) (_ : x ∈ keys Y q ×ˢ T) : 0 < W (q / denom q x.1) :=
    hw _ (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (den_dvd ..),hq.ne'⟩)
  simpa only [sum_product,mul_sum] using cauchy (keys Y q ×ˢ T)
    (fun x ↦ W (q / denom q x.1)) (fun x ↦ U q α (J x.2) x.1)
    (fun x ↦ V q c F D R β (I x.2) x.1) hw'

end
end
end ConductorCutoffs.Proj
