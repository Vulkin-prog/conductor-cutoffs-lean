module

public import ConductorCutoffs.UnitSupply

/-! # Common numerical constants in the three examples -/

namespace ConductorCutoffs.Examples
open Finset FreeNumerator PrimeVariance Real

@[expose] public section
noncomputable section

def C := 2 * cap^2
def δ := (2*C^4)⁻¹
def threshold := 100 + (C/δ)^2

variable {X U : ℝ} {q r s : ℕ}

theorem C_ge : 1 ≤ C := by unfold C; nlinarith [cap_ge]
theorem C_pos : 0 < C := zero_lt_one.trans_le C_ge
theorem cap_le : cap ≤ C := by unfold C; nlinarith [cap_ge]
theorem delta_pos : 0 < δ := by have := C_pos; unfold δ; positivity

theorem delta_le : δ ≤ 1/2 := by
  rw [δ,← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ C_ge))

theorem enough_size : 100 ≤ threshold := le_add_of_nonneg_right (sq_nonneg _)
theorem threshold_pos : 0 < threshold := lt_of_lt_of_le (by norm_num) enough_size

theorem combine (hr : Good r) (hs : Good s) : mass (2*r*s) ≤ C := by
  unfold C
  rw [sq,← mul_assoc]
  exact (mass_sub ..).trans (mul_le_mul ((mass_sub ..).trans
    (mul_le_mul mass_two hr (mass_nn _) (by norm_num))) hs (mass_nn _)
      (mul_nonneg (by norm_num) cap_pos.le))

theorem dense (hq : 0 < q) (hc : mass q ≤ C) : 2*δ ≤ density q := by
  have hh := (unit_mass q).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mass_nn q) hc 4) (Nat.cast_nonneg _))
  have hp := C_pos
  rw [δ,density]
  field_simp
  linarith

theorem many_units (hq : 0 < q) (hc : mass q ≤ C) (hx : threshold ≤ X) :
    δ * X ≤ ((copSet X q).card:ℝ) := by
  have hp := threshold_pos.trans_le hx
  have hδ := delta_pos
  have he : C/δ ≤ √X := le_sqrt_of_sq_le
    ((le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 100)).trans hx)
  have ht := (div_le_iff₀ hδ).mp he
  have hu := mul_le_mul_of_nonneg_left (hc.trans ht) (sqrt_nonneg X)
  rw [← mul_assoc,← sq,sq_sqrt hp.le] at hu
  linarith [(abs_le.mp (unit_error hq hp.le)).1,
    mul_le_mul_of_nonneg_left (dense hq hc) hp.le]

theorem many_primitive (hr : 0 < r) (ho : ¬2 ∣ r) (hg : Good r) (hu : U/2 ≤ (r:ℝ)) :
    δ * U ≤ ((primitive r).card:ℝ) := by
  let : NeZero r := ⟨hr.ne'⟩
  have hh := primitive_mass r ho
  rw [phiStar_eq_card, Int.cast_natCast] at hh
  have ht := hh.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mass_nn r) (le_trans hg cap_le) 4) (Nat.cast_nonneg _))
  have hp := C_pos
  rw [δ]
  field_simp
  linarith

theorem some_unit (hq : 0 < q) (hc : mass q ≤ C) (hx : threshold ≤ X) :
    ∃ m ∈ box X, m.Coprime q := by
  have hh := (mul_pos delta_pos (threshold_pos.trans_le hx)).trans_le (many_units hq hc hx)
  obtain ⟨m,hm⟩ := card_pos.mp (Nat.cast_pos.mp hh)
  exact ⟨m,(mem_filter.mp hm).1,(mem_filter.mp hm).2⟩

end
end
end ConductorCutoffs.Examples
