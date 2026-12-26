module

public import ConductorCutoffs.PrimitiveSample

/-! # Exact multiplier in the last dyad of conductors -/

namespace ConductorCutoffs.Signs
open Real Finset Filter ArithmeticFunction PrimeVariance
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {d e f g j k l m n p q r x z : ℕ} {a : ℤ} {X Y M N V Q D : ℝ}
open FreeNumerator
variable {F G : ℕ → ℝ}
variable {i t u v : ℕ} {u₀ v₀ : ℝ}

open PrimeLaw

theorem dyad_multiplier (hv : V/2 < f) (ht : (f:ℝ) ≤ V) (q : ℕ) :
    multiplier q V V f = ConductorCutoffs.density q f - 1 := by
  have hx : (0:ℝ) < f := by linarith
  have hf : 0 < f := by exact_mod_cast hx
  have hw (S : Finset ℕ) (hs : S ∈ (extra q f).powerset) :
      ¬V < (value f S:ℝ) ↔ value f S ∣ f := by
    have hu : 0 < ∏ p ∈ S, p := prod_pos fun p hp ↦
      (Nat.prime_of_mem_primeFactors (mem_sdiff.mp ((mem_powerset.mp hs) hp)).1).pos
    rw [not_lt]
    refine ⟨fun h ↦ ?_,fun h ↦ (Nat.cast_le.mpr (Nat.le_of_dvd hf h)).trans ht⟩
    have hh : ∏ p ∈ S, p = 1 := by
      by_contra hn
      have hl : 2 ≤ ∏ p ∈ S, p := by omega
      have he : f*2 ≤ value f S := Nat.mul_le_mul_left _ hl
      have hd : (f:ℝ)*2 ≤ (value f S:ℝ) := by exact_mod_cast he
      linarith
    simp [value,hh]
  have he := sum_filter_add_sum_filter_not (extra q f).powerset
    (fun S ↦ V < (value f S:ℝ)) (PrimeLaw.mass (extra q f))
  rw [filter_congr hw,normalized] at he
  change above q f V + cumulative q f f = 1 at he
  rw [cumulative_eq hf hf,ite_eq_left (dvd_refl _)] at he
  rw [multiplier,ite_eq_right (not_lt.mpr ht),ConductorCutoffs.density]
  linarith

theorem density_le (hh : p ∈ extra q f) :
    ConductorCutoffs.density q f ≤ 1 - (p:ℝ)⁻¹ := by
  have hu (i : ℕ) (hi : i ∈ extra q f) : 0 ≤ 1-(i:ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀
      (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hi).1).pos))
  change (∏ i ∈ extra q f, (1-(i:ℝ)⁻¹)) ≤ _
  rw [← mul_prod_erase _ _ hh]
  exact mul_le_of_le_one_right (hu _ hh)
    (prod_le_one₀ (fun i hi ↦ hu i (mem_of_mem_erase hi)) (fun i _ ↦
      sub_le_self 1 (by positivity : 0 ≤ (i:ℝ)⁻¹)))

theorem hit_lower (hv : V/2 < f) (ht : (f:ℝ) ≤ V) (hq : 0 < q)
    (hp : p.Prime) (hd : p ∣ q) (hb : ¬p ∣ f) (hf : f ∣ q) :
    (p:ℝ)⁻¹ ≤ -hit q V f := by
  have he : p ∈ extra q f := mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hq.ne'⟩,
    fun h ↦ hb (Nat.dvd_of_mem_primeFactors h)⟩
  rw [hit,ite_eq_left hf,dyad_multiplier hv ht]
  linarith [density_le he]

theorem phi_le (f : ℕ) : phi f ≤ f := by
  by_cases hf : f = 0
  · simp [phi,hf]
  have hu : ∑ i ∈ f.divisors, phi i = (f.totient:ℝ) := by
    simpa only [phi,Int.cast_sum,Int.cast_natCast] using congrArg (Int.cast (R := ℝ)) (sum_phiStar f)
  refine (single_le_sum (f := phi) (fun _ _ ↦ phi_nn _) (Nat.mem_divisors.mpr
    ⟨dvd_refl f,hf⟩)).trans ?_
  rw [hu]
  exact Nat.cast_le.mpr (Nat.totient_le _)

end
end
end ConductorCutoffs.Signs
