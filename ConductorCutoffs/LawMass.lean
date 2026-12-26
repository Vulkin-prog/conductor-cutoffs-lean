module

public import ConductorCutoffs.UniformConstants
public import ConductorCutoffs.Law

/-! # Two events in the prime selection law -/

namespace ConductorCutoffs
open Finset

@[expose] public section
noncomputable section

namespace PrimeLaw

variable {q f : ℕ} {S : Finset ℕ} {D : ℝ}

theorem value_ge (hq : 0 < q) (hf : f ∣ q) (hs : S ⊆ extra q f) :
    f ≤ value f S :=
  Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (value_dvd hq hf hs) hq) (dvd_mul_right f _)

theorem above_full (hq : 0 < q) (hf : f ∣ q) (hd : D < f) :
    above q f D = 1 := by
  rw [above,sum_filter_of_ne,normalized]
  intro S hs _
  exact hd.trans_le (Nat.cast_le.mpr (value_ge hq hf (mem_powerset.mp hs)))

theorem below_mass (hq : 0 < q) (hf : f ∣ q) (hd : (f:ℝ) ≤ D) :
    Examples.density q ≤ 1 - above q f D := by
  have hp := Nat.pos_of_dvd_of_pos hf hq
  have hg := Nat.totient_pos.mpr hp
  have hi : Examples.density q ≤ cumulative q f f := by
    rw [Examples.density,cumulative_eq hp hp,ite_eq_left (dvd_refl _),div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hg)
    calc
      _ ≤ f * (q.totient:ℝ) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le f)) (Nat.cast_nonneg _)
      _ = _ := by rw [← ratio_identity hq hf]; ring
  have ht := sum_filter_add_sum_filter_not (extra q f).powerset
    (fun S ↦ D < (value f S:ℝ)) (mass (extra q f))
  rw [normalized] at ht
  change above q f D + _ = 1 at ht
  rw [← ht,add_sub_cancel_left]
  refine hi.trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ mass_nonneg _ _ _))
  intro S hs
  obtain ⟨hb,he⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨hb,not_lt.mpr ((Nat.cast_le.mpr (Nat.le_of_dvd hp he)).trans hd)⟩

theorem above_two (hq : 0 < q) (hf : f ∣ q) (ht : 2 ∣ q) (ho : ¬2 ∣ f)
    (hd : D < 2*(f:ℝ)) : 1/2 ≤ above q f D := by
  have hm : 2 ∈ extra q f := mem_sdiff.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,ht,hq.ne'⟩,
      fun h ↦ ho (Nat.dvd_of_mem_primeFactors h)⟩
  have hb : (extra q f).filter (fun p ↦ ¬ p ≠ 2) = {2} := by
    ext p
    simp only [mem_filter,not_not,mem_singleton]
    exact and_iff_right_of_imp fun h ↦ h.symm ▸ hm
  let P (S : Finset ℕ) := ∀ p ∈ S, p ≠ 2
  have he := sum_filter_add_sum_filter_not (extra q f).powerset P (mass (extra q f))
  unfold P at he
  rw [normalized,all_selected,hb,prod_singleton] at he
  norm_num only [Nat.cast_ofNat,show (1:ℝ) - 2⁻¹ = 1/2 by norm_num] at he
  refine le_trans (le_of_eq (show (1:ℝ)/2 =
    ∑ S ∈ (extra q f).powerset with ¬P S, mass (extra q f) S by unfold P; linarith)) ?_
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ mass_nonneg _ _ _)
  intro S hs
  obtain ⟨hu,hn⟩ := mem_filter.mp hs
  have h2 : 2 ∈ S := by
    by_contra hh
    exact hn (fun p h h' ↦ hh (h' ▸ h))
  have hdv : 2*f ∣ value f S := by
    rw [mul_comm]
    exact mul_dvd_mul_left _ (dvd_prod_of_mem id h2)
  have hl := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (value_dvd hq hf (mem_powerset.mp hu)) hq) hdv
  exact mem_filter.mpr ⟨hu,hd.trans_le (by exact_mod_cast hl)⟩

end PrimeLaw

namespace Examples

variable {q f : ℕ} {F D : ℝ}

theorem nonpos (hq : 0 < q) (hf : f ∣ q) (h : D ≤ F) : multiplier q F D f ≤ 0 := by
  rw [multiplier]
  split
  · next he => rw [PrimeLaw.above_full hq hf (h.trans_lt he),sub_self]
  · exact sub_nonpos.mpr (PrimeLaw.above_bounds ..).1

theorem large_mult (hq : 0 < q) (hf : f ∣ q) (ht : 2 ∣ q) (ho : ¬2 ∣ f)
    (hc : mass q ≤ C) (h : (F < f ∧ (f:ℝ) ≤ D) ∨ ((f:ℝ) ≤ F ∧ D < 2*(f:ℝ))) :
    δ ≤ |multiplier q F D f| := by
  rw [multiplier]
  rcases h with ⟨h,h'⟩ | ⟨h,h'⟩
  · rw [ite_eq_left h]
    exact le_trans (by linarith [delta_pos] : δ ≤ 2*δ)
      ((dense hq hc).trans ((PrimeLaw.below_mass hq hf h').trans (le_abs_self _)))
  · rw [ite_eq_right h.not_gt,zero_sub,abs_neg]
    exact delta_le.trans ((PrimeLaw.above_two hq hf ht ho h').trans (le_abs_self _))

end Examples
end
end
end ConductorCutoffs
