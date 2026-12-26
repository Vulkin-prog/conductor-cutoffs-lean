module

public import ConductorCutoffs.LawMass

/-! # Counting the representations q = 2 r s

The interval for r can contain composite integers with repeated
prime factors. The reciprocal square-root divisor sum controls
both the density of units and the number of primitive characters.
-/

namespace ConductorCutoffs.Examples
open Finset FreeNumerator PrimeVariance
open scoped Classical

@[expose] public section
noncomputable section

def mods (Q : ℝ) (r : ℕ) :=
  (partners (Q/(2*r))).image (fun s ↦ 2*r*s)

def reps (Q U : ℝ) (q : ℕ) := (supply (U/2) U).filter (fun r ↦ q ∈ mods Q r)

variable {Q U L F D : ℝ} {q r : ℕ}

theorem mem_mods (hp : 0 < r) (hq : 0 < Q) (h : q ∈ mods Q r) :
    q ∈ box Q ∧ 2 ∣ q ∧ r ∣ q ∧ (Good r → mass q ≤ C) := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp h
  obtain ⟨hs,hg⟩ := mem_filter.mp hs
  obtain ⟨ha,hb⟩ := (mem_box (by positivity)).mp hs
  rw [div_lt_iff₀ (by positivity)] at ha
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hb
  refine ⟨(mem_box hq.le).mpr ?_,dvd_mul_of_dvd_left (dvd_mul_right ..) _,
    dvd_mul_of_dvd_left (dvd_mul_left ..) _,fun hr ↦ combine hr hg⟩
  push_cast
  rwa [mul_comm (2 * (r:ℝ)), and_iff_right ha]

theorem mods_count (hp : 0 < r) (hu : (r:ℝ) ≤ Q) :
    Q/(6*r) ≤ ((mods Q r).card:ℝ) := by
  rw [mods,card_image_of_injective _ (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left
    (by positivity : 0 < 2*r) h)]
  have he : 1/2 ≤ Q/(2*r) := by rw [le_div_iff₀ (by positivity)]; linarith
  convert partner_count he using 1
  ring

theorem small_choice (hl : 100 ≤ min F D) :
    ∃ r : ℕ, 0 < r ∧ ¬2 ∣ r ∧ Good r ∧ (r:ℝ) ≤ max F D ∧ (r:ℝ) ≤ 2*min F D ∧
      ((F < r ∧ (r:ℝ) ≤ D) ∨ ((r:ℝ) ≤ F ∧ D < 2*(r:ℝ))) := by
  obtain ⟨hf,hd⟩ := le_min_iff.mp hl
  by_cases h : F < 3*D/4
  · obtain ⟨r,hr,hp⟩ := supply_one (A := F) (B := 4*F/3) hf
      (by linarith) (by linarith) (by linarith)
    obtain ⟨⟨ha,hb⟩,ho,hg⟩ := (mem_supply (by linarith) (by linarith)).mp hr
    refine ⟨r,hp,ho,hg,le_trans ?_ (le_max_right ..),?_,Or.inl ⟨ha,by linarith⟩⟩
    · linarith
    · rw [min_eq_left (show F ≤ D by linarith)]; linarith
  · obtain ⟨r,hr,hp⟩ := supply_one (A := D/2) (B := 3*D/4) hd
      (by linarith) (by linarith) (by linarith)
    obtain ⟨⟨ha,hb⟩,ho,hg⟩ := (mem_supply (by linarith) (by linarith)).mp hr
    refine ⟨r,hp,ho,hg,le_trans ?_ (le_max_right ..),?_,Or.inr ⟨by linarith,by linarith⟩⟩
    · linarith
    · rcases le_total F D with he|he
      · rw [min_eq_left he]; linarith
      · rw [min_eq_right he]; linarith

theorem mem_reps (hq : 0 < Q) (hu : 0 < U) (h : r ∈ reps Q U q) :
    0 < r ∧ U/2 < (r:ℝ) ∧ (r:ℝ) ≤ U ∧ ¬2 ∣ r ∧ Good r ∧
    q ∈ box Q ∧ 2 ∣ q ∧ r ∣ q ∧ mass q ≤ C := by
  obtain ⟨hr,hm⟩ := mem_filter.mp h
  obtain ⟨⟨ha,hb⟩,ho,hg⟩ := (mem_supply (by positivity) hu.le).mp hr
  have hp := Nat.cast_pos.mp (lt_trans (by positivity) ha)
  obtain ⟨hh,ht,hd,hc⟩ := mem_mods hp hq hm
  exact ⟨hp,ha,hb,ho,hg,hh,ht,hd,hc hg⟩

theorem rep_gain (hq : 0 < Q) (hu : 0 < max F D) (h : r ∈ reps Q (max F D) q) :
    r ∣ q ∧ δ * max F D ≤ ((primitive r).card:ℝ) ∧ δ ≤ |multiplier q F D r| := by
  obtain ⟨hp,ha,hb,ho,hg,hh,ht,hd,hc⟩ := mem_reps hq hu h
  refine ⟨hd,many_primitive hp ho hg ha.le,large_mult (pos_box hh) hd ht ho hc ?_⟩
  rcases le_total (r:ℝ) F with he|he
  · exact Or.inr ⟨he,by linarith [le_max_right F D]⟩
  · rcases he.eq_or_lt with he|he
    · exact Or.inr ⟨he.ge,by linarith [le_max_right F D]⟩
    · exact Or.inl ⟨he,(le_max_iff.mp hb).resolve_left he.not_ge⟩

theorem reps_count (hu : 100 ≤ U) (huq : U ≤ Q) :
    Q/96 ≤ ∑ q ∈ box Q, ((reps Q U q).card:ℝ) := by
  have hp : 0 < U := by linarith
  have hq := hp.trans_le huq
  have hsize := supply_count hu (show 0 ≤ U/2 by positivity)
    (show U ≤ 2*U by linarith) (by linarith)
  have he (r : ℕ) (hr : r ∈ supply (U/2) U) :
      Q/(6*U) ≤ ∑ q ∈ box Q, if q ∈ mods Q r then (1:ℝ) else 0 := by
    obtain ⟨⟨ha,hb⟩,_⟩ := (mem_supply (by positivity) hp.le).mp hr
    have hrp := Nat.cast_pos.mp (lt_trans (by positivity) ha)
    have hs : mods Q r ⊆ box Q := fun _ h ↦ (mem_mods hrp hq h).1
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul,mul_one]
    exact (div_le_div_of_nonneg_left hq.le (by positivity) (by gcongr)).trans
      (mods_count hrp (hb.trans huq))
  calc
    _ = U/16 * (Q/(6*U)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsize (by positivity : 0 ≤ Q/(6*U))
    _ = ∑ _r ∈ supply (U/2) U, Q/(6*U) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := sum_le_sum he
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun q _ ↦ ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,reps]

end
end
end ConductorCutoffs.Examples
