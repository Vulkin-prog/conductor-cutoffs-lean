module

public import ConductorCutoffs.PrimitiveAverages

/-! # Splitting the product at the greatest common divisor -/

namespace ConductorCutoffs.Signs
open Real Finset Filter ArithmeticFunction PrimeVariance
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {d e f g h j k l m n p q r x z : ℕ} {a : ℤ} {X Y M N V Q D : ℝ}
open FreeNumerator
variable {F G : ℕ → ℝ}
open Resonator

theorem avg_nonneg (d : ℕ) {F : ℕ → ℝ} (h : ∀ n, 0 ≤ F n) : 0 ≤ avg d F :=
  div_nonneg (sum_nonneg fun _ _ ↦ h _) (Nat.cast_nonneg _)

theorem lcm_gaps (d e : ℕ) (hg : 0 < d.gcd e) :
    d.lcm e = d.gcd e * (gap e d * gap d e) := by
  have hh : (gap e d).Coprime (gap d e) := by
    rw [gap,gap,Nat.gcd_comm e]
    exact Nat.coprime_div_gcd_div_gcd hg
  rw [← hh.lcm_eq_mul,← Nat.lcm_mul_left, gap_mul d e,Nat.gcd_comm d e,gap_mul]

theorem Good.gap_cop (hd : Good a d) (e : ℕ) : (d.gcd e).Coprime (gap e d) := by
  rw [Nat.gcd_comm]
  exact (Nat.squarefree_mul_iff.mp (show Squarefree (e.gcd d * gap e d) by
    rw [gap_mul]; exact hd.sf)).1

theorem Good.gap_orth (hd : Good a d) (he : Good a e) :
    (d.gcd e).Coprime (gap e d * gap d e) ∧ (gap e d).Coprime (gap d e) := by
  refine ⟨(hd.gap_cop e).mul_right (by rw [Nat.gcd_comm];exact he.gap_cop d),?_⟩
  rw [gap,gap,Nat.gcd_comm e]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hd.pos)

theorem Good.pair (hd : Good a d) (he : Good a e) (n : ℕ) :
    U a d n * U a e n =
    U a (d.gcd e) n ^ 2 * (U a (gap e d) n * U a (gap d e) n) := by
  have hm := U_mul (a := a) (n := n) (hd.gap_cop e)
  have hn := U_mul (a := a) (n := n) (he.gap_cop d)
  rw [Nat.gcd_comm d e,gap_mul,Nat.gcd_comm] at hm
  rw [Nat.gcd_comm e d,gap_mul] at hn
  rw [hm,hn,sq]
  ring

theorem Good.factor (hd : Good a d) (he : Good a e) (T : ℝ → ℝ)
    (ht : ∀ x y, T (x*y) = T x*T y) (hs : ∀ x, T (x^2) = x^2) :
    avg (d.lcm e) (fun n ↦ T (U a d n * U a e n)) =
      ((d.gcd e).totient:ℝ)/(d.gcd e) * (avg (gap e d) (fun n ↦ T (U a (gap e d) n)) *
        avg (gap d e) (fun n ↦ T (U a (gap d e) n))) := by
  obtain ⟨h₀,h₁⟩ := hd.gap_orth he
  have hg := hd.down (Nat.gcd_dvd_left d e)
  have hc (j : ℕ) : Cycle j (fun n ↦ T (U a j n)) :=
    fun _ _ h ↦ congrArg _ (U_cycle _ _ h)
  have hh := (hc (gap e d)).up (dvd_mul_right _ (gap d e))
  have hk := (hc (gap d e)).up (dvd_mul_left _ (gap e d))
  have hm := gap_pos e hd.pos
  have hn := gap_pos d he.pos
  simp only [hd.pair he,ht,hs]
  rw [lcm_gaps _ _ hg.pos,(U_cycle a (d.gcd e)).square.avg_mul (hh.mul hk) hg.pos
    (Nat.mul_pos hm hn) h₀,hg.square,(hc _).avg_mul (hc _) hm hn h₁]

end
end
end ConductorCutoffs.Signs
