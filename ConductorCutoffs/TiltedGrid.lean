module

public import ConductorCutoffs.BlockChoices
public import ConductorCutoffs.EulerPrices

/-! # The grid and the character charge for multiplicative weights -/

namespace ConductorCutoffs.Tilted
open Real Finset Filter FreeNumerator Sieve Proj
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {X N M F D V R Y L Q C U T₁ T₂ : ℝ} {w v : ℕ → ℝ} {q f : ℕ} {κ : Type*}
    {α β : ℕ → ℂ} {T : Finset κ} {I J : κ → Finset ℕ}

theorem charge_eq (hw : Tilt w) (_hq : 0 < q) :
    charge w q = w q * Euler.J w q := by
  rw [charge,← Nat.sum_div_divisors q w,Euler.J,Euler.divisors,mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  have he : w q = w (q/d) * w d := by
    rw [← hw.mul (Grids.div_pos hd) (Nat.pos_of_mem_divisors hd),
      Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
  rw [he,mul_assoc,mul_inv_cancel₀ (hw.pos (Nat.pos_of_mem_divisors hd)).ne',mul_one]

theorem grid (h : Grids.Chunks M α T J) (hw : Tilt w) (hy : 0 ≤ Y) (q : ℕ) :
    Grids.A q Y w α T J ≤ Euler.J w q * ((56*M+8*Y)*M) := by
  have hm := h.size
  rw [Grids.A,Euler.J,Euler.divisors,← Nat.sum_div_divisors q (fun d ↦ (w d)⁻¹),
    sum_mul,sum_filter]
  refine sum_le_sum fun d hd ↦ ?_
  have hp := hw.pos (Grids.div_pos hd)
  split
  next hdy =>
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hpos := Nat.pos_of_mem_divisors hd
    exact (single_le_sum (fun n _ ↦ Grids.block_nn α T J n)
      (Nat.mem_divisors.mpr ⟨dvd_refl d,hpos.ne'⟩)).trans
        ((Grids.grid h hpos).trans (mul_le_mul_of_nonneg_right (by linarith [le_box hy hdy])
          (by linarith)))
  next => positivity

theorem B_pos (hq : 0 < q) {H : ℕ → ℝ} (hh : ∀ {s}, 0 < s → 0 ≤ H s)
    (R : ℝ) (β : ℕ → ℂ) (T : Finset κ) (I : κ → Finset ℕ) :
    0 ≤ B q R H (fun _ ↦ 1) β T I := by
  apply sum_nonneg
  intro f hf
  rw [one_mul]
  have hp := Grids.div_pos (Nat.mem_divisors.mpr ⟨(mem_filter.mp hf).2,hq.ne'⟩)
  exact mul_nonneg (hh hp) (packet_nonneg q β T I f)

theorem basic (p : Logs X L) (h : Grids.Chunks M α T J) (hw : Tilt w)
    (h0 : 0 < q) (hq : (q:ℝ) ≤ 2*X) (hr : 0 < R) (hy : 0 < Y)
    (c : ℕ) (F D : ℝ) (β : ℕ → ℂ) (I : κ → Finset ℕ) :
    ‖block q c F D R Y α β T I J‖^2 ≤
      cost L M R Y 1 * (Euler.J w q * B q R (charge w) (fun _ ↦ 1) β T I) := by
  have hm := zero_le_one.trans h.size
  have hw' (s) (hs : s ∈ q.divisors) := hw.pos (Nat.pos_of_mem_divisors hs)
  refine (estimate p hr.le hy h0 hq hw' ..).trans ?_
  rw [← mul_assoc,mul_left_comm _ (Euler.J w q),← mul_assoc (Euler.J w q)]
  apply mul_le_mul_of_nonneg_right _ (B_pos h0 (fun {s} hs ↦ ?_) _ _ _ _)
  · refine (mul_le_mul_of_nonneg_right (grid h hw hy.le q)
      (by positivity : 0 ≤ 2*L^2*(R/Y))).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ((Euler.J_weight hw).nn h0)
    simpa only [mul_one] using cost_mul p hm hr.le hy.le (by norm_num : (0:ℝ) ≤ 1)
  · rw [charge_eq hw hs]
    exact mul_nonneg (hw.pos hs).le ((Euler.J_weight hw).nn hs)

end
end
end ConductorCutoffs.Tilted
