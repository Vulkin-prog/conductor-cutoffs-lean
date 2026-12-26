module

public import ConductorCutoffs.NonunitSpike
public import ConductorCutoffs.ManyConductors

/-! # Lower bounds at a single pair of indices -/

namespace ConductorCutoffs.Examples
open Finset FreeNumerator PrimeVariance Real
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {X M N Q F D : ℝ} {n q m : ℕ}

theorem totient_window (hq : 0 < Q) (hd : 0 < D) (q : ℕ) :
    δ^2 * D * ((reps Q D q).card:ℝ) ≤ ∑ r ∈ window q D, (r.totient:ℝ) := by
  have hs : reps Q D q ⊆ window q D := by
    intro r hr
    obtain ⟨_,ha,hb,ho,_,hh,_,he,_⟩ := mem_reps hq hd hr
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨he,(pos_box hh).ne'⟩,ho⟩,by linarith,hb⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ Nat.cast_nonneg _))
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun r hr ↦ ?_
  obtain ⟨hp,ha,_,_,hg,_⟩ := mem_reps hq hd hr
  have he := dense hp (le_trans hg cap_le)
  rw [density,le_div_iff₀ (by positivity)] at he
  calc
    _ ≤ δ * D := mul_le_mul_of_nonneg_right (pow_le_of_le_one delta_pos.le
      (by linarith [delta_le]) (by decide : 2 ≠ 0)) hd.le
    _ ≤ 2*δ * r := by nlinarith [delta_pos]
    _ ≤ _ := he

theorem norm_sum_real {ι : Type*} (S : Finset ι) (g : ι → ℝ) :
    ‖∑ i ∈ S, (g i:ℂ)‖ = |∑ i ∈ S, g i| := by
  rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]

variable [NeZero q]

theorem near_lower (hq : 0 < Q) (hd : 0 < D) (h : q ∈ box Q) (ht : 2 ∣ q)
    (hn : n.Coprime q) (j : ℕ) (F : ℝ) :
    δ^2 * D * ((reps Q D q).card:ℝ) ≤
      2*Q * ‖kernel q (nearClass q (2^(j+1)) n) F D (2^(j+1)) n‖ := by
  have hp := NeZero.pos q
  rw [near_kernel ht hn,norm_div,Complex.norm_natCast]
  have he : ‖∑ r ∈ window q D, (r.totient:ℂ)‖ = |∑ r ∈ window q D, (r.totient:ℝ)| := by
    simpa only [Complex.ofReal_natCast] using norm_sum_real (window q D) (fun r ↦ r.totient)
  rw [he]
  refine le_trans ((totient_window hq hd q).trans (le_abs_self _)) ?_
  calc
    _ = (q:ℝ) * (|∑ r ∈ window q D, (r.totient:ℝ)| / q) := by
      rw [mul_div_cancel₀ _ (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_box hq.le h) (by positivity)

theorem aligned (hm : m.Coprime q) (hn : n.Coprime q) (F D : ℝ) :
    kernel q (↑(m*n):ℤ) F D m n =
      (∑ χ : DC q, (multiplier q F D χ.conductor:ℂ)) / q.totient := by
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (hm.mul_left hn)
  have hc : IsUnit ((↑(m*n):ℤ) : ZMod q) := by rw [Int.cast_natCast]; exact hu
  rw [kernel_law hc (hm.mul_left hn),div_eq_mul_inv,mul_comm _ (q.totient:ℂ)⁻¹]
  refine congrArg (_ * ·) (sum_congr rfl fun χ _ ↦ ?_)
  have ht : ‖χ ↑(m*n)‖ = 1 := χ.unit_norm_eq_one hu.unit
  rw [Int.cast_natCast,mul_assoc,mul_comm (conj _),Complex.mul_conj',ht]
  simp

theorem aligned_lower (hq : 0 < Q) (hu : 0 < max F D) (hd : D ≤ F)
    (h : q ∈ box Q) (hm : m.Coprime q) (hn : n.Coprime q) :
    δ^2 * max F D * ((reps Q (max F D) q).card:ℝ) ≤
      2*Q * ‖kernel q (↑(m*n):ℤ) F D m n‖ := by
  rw [aligned hm hn,norm_div,Complex.norm_natCast,norm_sum_real]
  have hp := Nat.totient_pos.mpr (NeZero.pos q)
  have hh := aggregate_aligned (q := q) hq hu hd
  refine le_trans (hh.trans (neg_le_abs _)) ?_
  calc
    _ = (q.totient:ℝ) * (|∑ χ : DC q, multiplier q F D χ.conductor| / q.totient) := by
      rw [mul_div_cancel₀ _ (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (Nat.totient_le q)).trans (le_box hq.le h)) (by positivity)

end
end
end ConductorCutoffs.Examples
