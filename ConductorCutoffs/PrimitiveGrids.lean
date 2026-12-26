module

public import FreeNumerator.Induced
public import ConductorCutoffs.SmallDivisors

/-! # The primitive large sieve on a family of divisible moduli

Adapted from Brice Pouly, FreeNumerator/Farey.lean (see NOTICE). Here
the denominator of a common grid is bounded by the product divided
by a prescribed common divisor. The resulting factor is needed before
summing over the small divisors of the conductor.
-/

namespace ConductorCutoffs
open Finset FreeNumerator PrimeVariance FreeNumerator.Conduct

@[expose] public section
noncomputable section

namespace Sieve
variable {R N : ℝ} {a b d : ℕ}

theorem lcm_bound (hr : 0 ≤ R) (hd : 0 < d) (ha : a ∈ box R) (hb : b ∈ box R)
    (hda : d ∣ a) (hdb : d ∣ b) :
    (a.lcm b : ℝ) ≤ (2*R)^2/d := by
  have hh := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b (pos_box ha))
    (Nat.dvd_gcd hda hdb)
  rw [le_div_iff₀ (by positivity),← Nat.cast_mul,sq]
  refine le_trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ hh)) ?_
  rw [Nat.lcm_mul_gcd,Nat.cast_mul]
  exact mul_le_mul (le_box hr ha) (le_box hr hb) (by positivity) (by positivity)

theorem additive_grid (hr : 0 ≤ R) (hn : 1 ≤ 2*N) (hd : 0 < d) (β : ℕ → ℂ) :
    ∑ f ∈ box R with d ∣ f, Additive.energy β N f ≤
      (56*N+16*R^2/d) * l2 (box N) β ^ 2 := by
  let A := (box R).filter (d ∣ ·)
  let q (l : A) := l.val
  let : ∀ l, NeZero (q l) := fun l => ⟨(pos_box (mem_filter.mp l.property).1).ne'⟩
  have hc : Farey.CommonBound q ((2*R)^2/d) := by
    intro i j
    obtain ⟨hi,hdi⟩ := mem_filter.mp i.property
    obtain ⟨hj,hdj⟩ := mem_filter.mp j.property
    exact ⟨(q i).lcm (q j),Nat.lcm_pos (pos_box hi) (pos_box hj),
      lcm_bound hr hd hi hj hdi hdj,Nat.dvd_lcm_left ..,Nat.dvd_lcm_right ..⟩
  have ht (m : ℤ) (hm : m ∈ Additive.signed (box N)) : 0 ≤ m ∧ (m:ℝ) ≤ ((0:ℤ):ℝ)+2*N := by
    obtain ⟨n,hn',rfl⟩ := mem_image.mp hm
    rw [Int.cast_zero,zero_add,Int.cast_natCast]
    exact ⟨by omega,le_box (by linarith) hn'⟩
  have hall := Farey.sieve q Subtype.val_injective hc (by positivity) hn
    _ _ ht (fun m => β m.toNat)
  rw [← sum_coe_sort A,← Additive.energy_sum q,l2_sq]
  simp only [Additive.sum_signed,Int.toNat_natCast,Int.cast_natCast] at hall
  rw [show 56*N+16*R^2/d = 28*(2*N)+4*((2*R)^2/d) by ring]
  exact hall

theorem primitive_grid (hr : 0 ≤ R) (hn : 1 ≤ 2*N) (hd : 0 < d) (β : ℕ → ℂ) :
    ∑ f ∈ box R with d ∣ f, primitiveSq β (box N) f ≤
      (56*N+16*R^2/d) * l2 (box N) β ^ 2 := by
  refine le_trans (sum_le_sum ?_) (additive_grid hr hn hd β)
  intro f hf
  have hf' := pos_box (mem_filter.mp hf).1
  have ht := Nat.totient_pos.mpr hf'
  exact (le_mul_of_one_le_left (prim_nn ..) ((one_le_div (by positivity)).mpr
    (by exact_mod_cast Nat.totient_le f))).trans (bessel hf' N β)

def PrimitiveBound (N R B : ℝ) (w : ℕ → ℝ) : Prop :=
  ∀ β : ℕ → ℂ, ∑ f ∈ box R, w f * primitiveSq β (box N) f ≤ B * l2 (box N) β ^ 2

theorem primitive_one (hr : 0 ≤ R) (hn : 1 ≤ 2*N) :
    PrimitiveBound N R (56*N+16*R^2) (fun _ ↦ 1) := by
  intro β
  simpa using primitive_grid hr hn (by decide : 0 < 1) β

end Sieve
end
end
end ConductorCutoffs
