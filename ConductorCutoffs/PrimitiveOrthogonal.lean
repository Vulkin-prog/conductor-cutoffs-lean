module

public import ConductorCutoffs.PrimitivePair

/-! # Orthogonality and the absolute product estimate of §7 -/

namespace ConductorCutoffs.Signs
open Real Finset Filter ArithmeticFunction PrimeVariance
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {d e f g h j k l m n p q r x z : ℕ} {a : ℤ} {X Y M N V Q D : ℝ}
variable {F G : ℕ → ℝ}
open Resonator

theorem Good.orth (hd : Good a d) (he : Good a e) :
    avg (d.lcm e) (fun n ↦ U a d n * U a e n) =
      if d = e then (d.totient:ℝ)/d else 0 := by
  by_cases hh : d = e
  · subst e
    simpa [sq] using hd.square
  have hn : gap e d ≠ 1 ∨ gap d e ≠ 1 := by
    by_contra! h
    apply hh
    have h₀ := gap_mul d e
    have h₁ := gap_mul e d
    rw [h.2,mul_one] at h₀
    rw [h.1,mul_one,Nat.gcd_comm] at h₁
    exact h₁.symm.trans h₀
  rw [ite_eq_right hh]
  refine Eq.trans (hd.factor he id (fun _ _ ↦ rfl) (fun _ ↦ rfl)) ?_
  simp only [id,(hd.down (gap_dvd e d)).mean,(he.down (gap_dvd d e)).mean]
  rcases hn with h|h <;> simp [h]

theorem Good.R_abs (hd : Good a d) (he : Good a e) :
    avg (d.lcm e) (fun n ↦ |U a d n * U a e n|) ≤ 2^delta d e * gcdKernel d e := by
  rw [hd.factor he abs abs_mul (fun _ ↦ abs_of_nonneg (sq_nonneg _))]
  have hg := Nat.gcd_pos_of_pos_left e hd.pos
  have hu : ((d.gcd e).totient:ℝ)/(d.gcd e) ≤ 1 :=
    (div_le_one (by exact_mod_cast hg : (0:ℝ) < d.gcd e)).mpr (by exact_mod_cast Nat.totient_le _)
  refine (mul_le_of_le_one_left (mul_nonneg (avg_nonneg _ fun _ ↦ abs_nonneg _)
    (avg_nonneg _ fun _ ↦ abs_nonneg _)) hu).trans ?_
  refine (mul_le_mul (hd.down (gap_dvd e d)).absolute (he.down (gap_dvd d e)).absolute
      (avg_nonneg _ fun _ ↦ abs_nonneg _) (by positivity)).trans_eq ?_
  rw [kernel_gap hd.pos he.pos,delta,pow_add,omega,omega]
  ring

def pairAt (a : ℤ) (d e m n : ℕ) := U a d (m*n) * U a e (m*n)

theorem pair_cycle (a : ℤ) (d e m : ℕ) : Cycle (d.lcm e) (pairAt a d e m) :=
  (((U_cycle a d).up (Nat.dvd_lcm_left d e)).mul
    ((U_cycle a e).up (Nat.dvd_lcm_right d e))).scale m

theorem pair_nonunit (h : ¬ m.Coprime (d.lcm e)) (n : ℕ) : pairAt a d e m n = 0 := by
  by_cases hd : (m*n).Coprime d
  · have he : ¬ (m*n).Coprime e := fun he ↦ h (((hd.of_dvd_left (dvd_mul_right m n)).mul_right
      (he.of_dvd_left (dvd_mul_right m n))).of_dvd_right (Nat.lcm_dvd_mul d e))
    simp [pairAt,U,R,he]
  simp [pairAt,U,R,hd]

theorem Good.fixed (hd : Good a d) (he : Good a e) (m : ℕ) :
    avg (d.lcm e) (pairAt a d e m) =
        (if d = e ∧ m.Coprime d then (d.totient:ℝ)/d else 0) ∧
    avg (d.lcm e) (fun n ↦ |pairAt a d e m n|) ≤ 2^delta d e * gcdKernel d e := by
  by_cases h : m.Coprime (d.lcm e)
  · have H := ((U_cycle a d).up (Nat.dvd_lcm_left d e)).mul
      ((U_cycle a e).up (Nat.dvd_lcm_right d e))
    have hl := Nat.lcm_pos hd.pos he.pos
    have hu := h.of_dvd_right (Nat.dvd_lcm_left d e)
    unfold pairAt
    rw [H.avg_scale hl h,H.abs.avg_scale hl h]
    refine ⟨(hd.orth he).trans ?_,hd.R_abs he⟩
    by_cases hh : d = e
    · rw [ite_eq_left hh,ite_eq_left ⟨hh,hu⟩]
    rw [ite_eq_right hh,ite_eq_right (fun h ↦ hh h.1)]
  have hn : ¬ (d = e ∧ m.Coprime d) := by
    rintro ⟨rfl,h₀⟩
    exact h (by simpa using h₀)
  simpa [avg,fun n ↦ pair_nonunit (a := a) h n,hn] using
    (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^delta d e) (gcdKernel_nonneg d e))

end
end
end ConductorCutoffs.Signs
