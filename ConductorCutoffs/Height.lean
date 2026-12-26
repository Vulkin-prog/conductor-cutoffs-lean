module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Reduced positive ratios and the height kernel in §9 -/

namespace ConductorCutoffs

@[expose] public section
noncomputable section

/-- Numerator of `v/u` in reduced form, for positive arguments. -/
def topPart (v u : ℚ) : ℕ := (v/u).num.natAbs

/-- The height of the positive ratio `v/u`. -/
def height (v u : ℚ) : ℕ := max (topPart v u) (topPart u v)

def heightKernel (v u : ℚ) : ℝ := (height v u : ℝ)⁻¹

variable {v u : ℚ} {a b : ℕ}

theorem top_pos (hv : 0 < v) (hu : 0 < u) : 0 < topPart v u := by
  exact Int.natAbs_pos.mpr (Rat.num_pos.mpr (div_pos hv hu)).ne'

theorem top_flip (hv : 0 < v) (hu : 0 < u) : topPart u v = (v/u).den := by
  have hn := (Rat.num_pos.mpr (div_pos hu hv)).ne'
  rw [← inv_div, Rat.den_inv, ite_eq_right hn, topPart]

theorem top_coprime (hv : 0 < v) (hu : 0 < u) :
    Nat.Coprime (topPart v u) (topPart u v) := by
  rw [top_flip hv hu]
  exact (v/u).reduced

theorem top_ratio (hv : 0 < v) (hu : 0 < u) :
    (topPart v u : ℚ) / topPart u v = v/u := by
  rw [top_flip hv hu, topPart, ← Int.cast_natCast, Int.natCast_natAbs,
    abs_of_pos (Rat.num_pos.mpr (div_pos hv hu)), Rat.num_div_den]

theorem top_unique (hb : 0 < b) (h : Nat.Coprime a b)
    (he : v/u = (a : ℚ)/b) : topPart v u = a := by
  have hn := Rat.num_div_eq_of_coprime (a := (a : ℤ)) (b := (b : ℤ))
    (by exact_mod_cast hb) (by simpa using h)
  rw [topPart, he, ← Int.cast_natCast, ← Int.cast_natCast b, hn, Int.natAbs_natCast]

theorem parts_unique (ha : 0 < a) (hb : 0 < b) (h : Nat.Coprime a b)
    (he : v/u = (a : ℚ)/b) : topPart v u = a ∧ topPart u v = b :=
  ⟨top_unique hb h he, top_unique ha h.symm (by rw [← inv_div, he, inv_div])⟩

theorem height_symm (v u : ℚ) : height v u = height u v := max_comm _ _

theorem height_pos (hv : 0 < v) (hu : 0 < u) : 0 < height v u :=
  (top_pos hv hu).trans_le (le_max_left _ _)

@[simp] theorem height_self (hv : 0 < v) : height v v = 1 := by
  simp [height, topPart, div_self hv.ne']

theorem height_kernel_symm (v u : ℚ) : heightKernel v u = heightKernel u v := by
  rw [heightKernel, heightKernel, height_symm]

theorem heightKernel_nonneg (v u : ℚ) : 0 ≤ heightKernel v u := by
  unfold heightKernel
  positivity

@[simp] theorem heightKernel_self (hv : 0 < v) : heightKernel v v = 1 := by
  rw [heightKernel, height_self hv, Nat.cast_one, inv_one]

/-- The rational definition agrees with the normalized gcd for natural indices. -/
theorem top_nat (ha : 0 < a) (hb : 0 < b) :
    topPart a b = a / a.gcd b := by
  have hd := Nat.gcd_pos_of_pos_left b ha
  have hh : 0 < b / a.gcd b := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hd
  refine top_unique hh (Nat.coprime_div_gcd_div_gcd hd) ?_
  rw [Nat.cast_div (Nat.gcd_dvd_left _ _) (by positivity),
    Nat.cast_div (Nat.gcd_dvd_right _ _) (by positivity), div_div_div_cancel_right₀ (by positivity)]

theorem heightKernel_nat (ha : 0 < a) (hb : 0 < b) :
    heightKernel a b = (a.gcd b : ℝ) / (max a b : ℕ) := by
  have hd := Nat.gcd_pos_of_pos_left b ha
  rw [heightKernel, height, top_nat ha hb, top_nat hb ha, Nat.gcd_comm b a, Nat.cast_max,
    Nat.cast_div (Nat.gcd_dvd_left _ _) (by positivity),
    Nat.cast_div (Nat.gcd_dvd_right _ _) (by positivity), Nat.cast_max,
    max_div_div_right (by positivity), inv_div]

end
end
end ConductorCutoffs
