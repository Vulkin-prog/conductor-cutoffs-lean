module

public import ConductorCutoffs.MassAverage

/-! # Many good odd conductors in any fixed subinterval

This replaces both the use of primes near the smaller cutoff and
the restriction to odd squarefree indices near the larger cutoff.
-/

namespace ConductorCutoffs.Examples
open Finset FreeNumerator Real
open scoped Classical

@[expose] public section
noncomputable section

def band (A B : ℝ) := Ioc ⌊A⌋₊ ⌊B⌋₊

def supply (A B : ℝ) := ((band A B).filter fun r ↦ ¬2 ∣ r).filter Good

variable {X A B : ℝ} {d r : ℕ}

theorem mem_band (ha : 0 ≤ A) (hb : 0 ≤ B) :
    r ∈ band A B ↔ A < r ∧ (r:ℝ) ≤ B := by
  rw [band,mem_Ioc,Nat.floor_lt ha,Nat.le_floor_iff hb]

theorem band_size (ha : 0 ≤ A) (hab : A ≤ B) :
    |((band A B).card:ℝ) - (B-A)| ≤ 1 := by
  rw [band,Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono hab)]
  rw [abs_le]
  constructor <;> linarith [Nat.floor_le ha,Nat.floor_le (ha.trans hab),
    Nat.lt_floor_add_one A,Nat.lt_floor_add_one B]

theorem multiple_size (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 < d) :
    ((band A B).filter (d ∣ ·)).card = (band (A/d) (B/d)).card := by
  have he (m : ℕ) : m ∈ band (A/d) (B/d) ↔ d*m ∈ band A B := by
    rw [mem_band (by positivity) (by positivity),mem_band ha hb,div_lt_iff₀ (by positivity),
      le_div_iff₀ (by positivity),Nat.cast_mul,mul_comm (d:ℝ)]
  symm
  refine card_bij' (fun m _ ↦ d*m) (fun n _ ↦ n/d)
    (fun _ h ↦ mem_filter.mpr ⟨(he _).mp h,dvd_mul_right ..⟩) ?_
    (fun _ _ ↦ Nat.mul_div_cancel_left _ hd)
    (fun _ h ↦ Nat.mul_div_cancel' (mem_filter.mp h).2)
  intro n hn
  rw [he,Nat.mul_div_cancel' (mem_filter.mp hn).2]
  exact (mem_filter.mp hn).1

theorem odd_size (ha : 0 ≤ A) (hab : A ≤ B) :
    (B-A)/2 - 2 ≤ (((band A B).filter fun r ↦ ¬2 ∣ r).card:ℝ) := by
  have he := card_filter_add_card_filter_not (s := band A B) (fun r ↦ 2 ∣ r)
  rw [multiple_size ha (ha.trans hab) (by decide : 0 < 2)] at he
  have he' := congrArg (Nat.cast (R := ℝ)) he
  push_cast at he'
  have hl := (abs_le.mp (band_size ha hab)).1
  have hu := (abs_le.mp (band_size (by positivity : 0 ≤ A/2)
    (div_le_div_of_nonneg_right hab (by norm_num)))).2
  linarith

theorem mem_supply (ha : 0 ≤ A) (hb : 0 ≤ B) :
    r ∈ supply A B ↔ (A < r ∧ (r:ℝ) ≤ B) ∧ ¬2 ∣ r ∧ Good r := by
  simp only [supply,mem_filter,mem_band ha hb,and_assoc]

theorem supply_count (hx : 100 ≤ X) (ha : 0 ≤ A) (hb : B ≤ 2*X) (hu : X/4 ≤ B-A) :
    X/16 ≤ ((supply A B).card:ℝ) := by
  have hab : A ≤ B := by linarith
  have hs : ((band A B).filter fun r ↦ ¬2 ∣ r) ⊆ upto (2*X) := by
    intro n hn
    obtain ⟨hn,_⟩ := mem_filter.mp hn
    obtain ⟨h,h'⟩ := (mem_band ha (ha.trans hab)).mp hn
    exact (mem_upto (by linarith)).mpr ⟨Nat.cast_pos.mp (ha.trans_lt h), h'.trans hb⟩
  have h := enough (by linarith : 0 ≤ X) hs
  unfold supply
  linarith [odd_size ha hab]

theorem supply_one (hx : 100 ≤ X) (ha : 0 ≤ A) (hb : B ≤ 2*X) (hu : X/4 ≤ B-A) :
    ∃ r ∈ supply A B, 0 < r := by
  have hh : 0 < (supply A B).card := Nat.cast_pos (α := ℝ) |>.mp
    (lt_of_lt_of_le (by linarith) (supply_count hx ha hb hu))
  obtain ⟨r,hr⟩ := card_pos.mp hh
  exact ⟨r,hr,Nat.cast_pos.mp (ha.trans_lt ((mem_supply ha (by linarith)).mp hr).1.1)⟩

end
end
end ConductorCutoffs.Examples
