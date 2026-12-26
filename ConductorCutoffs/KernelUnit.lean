module

public import ConductorCutoffs.ConductorInner

/-! # Conductor expansion in the equal-cutoff case -/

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

def low (q : ℕ) (V : ℝ) := q.divisors.filter fun j : ℕ ↦ (j:ℝ) ≤ V

theorem mem_low : f ∈ low q V ↔ f ∈ q.divisors ∧ (f:ℝ) ≤ V := mem_filter

theorem low_dvd (hf : f ∈ low q V) : f ∣ q := Nat.dvd_of_mem_divisors (mem_low.mp hf).1

theorem mult_above (h : V < (r:ℝ)) (q : ℕ) : multiplier q V V r = 0 := by
  have he (S : Finset ℕ) (hs : S ∈ (PrimeLaw.extra q r).powerset) :
      V < (PrimeLaw.value r S:ℝ) := by
    have hu : 0 < ∏ p ∈ S, p := prod_pos fun p hp ↦
      (Nat.prime_of_mem_primeFactors (mem_sdiff.mp ((mem_powerset.mp hs) hp)).1).pos
    exact h.trans_le (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hu))
  rw [multiplier,ite_eq_left h,PrimeLaw.above,filter_true_of_mem he,PrimeLaw.normalized,sub_self]

theorem mult_nonpos (q f : ℕ) (V : ℝ) : multiplier q V V f ≤ 0 := by
  rcases lt_or_ge V (f:ℝ) with h|h
  · rw [mult_above h q]
  rw [multiplier,ite_eq_right (not_lt.mpr h)]
  exact sub_le_self _ (PrimeLaw.above_bounds q f V).1

theorem real_expansion [NeZero q] (ha : q.Coprime a.natAbs) (hu : (m*n).Coprime q) (V : ℝ) :
    kernel q a V V m n =
      (((∑ r ∈ low q V, multiplier q V V r * R a r (m*n)) / (q.totient:ℝ) : ℝ):ℂ) := by
  have hs : ∑ r ∈ low q V, multiplier q V V r * R a r (m*n) =
      ∑ r ∈ q.divisors, multiplier q V V r * R a r (m*n) :=
    sum_subset (filter_subset _ _) fun i hi hh ↦ by
      have ht : V < i := lt_of_not_ge (fun h ↦ hh (mem_low.mpr ⟨hi,h⟩))
      rw [mult_above ht,zero_mul]
  have hm (χ : DC q) (_ : χ ∈ univ) : χ.conductor ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne _⟩
  rw [kernel_law (unit_int ha) hu,hs,Complex.ofReal_div,Complex.ofReal_natCast,div_eq_inv_mul,
    Complex.ofReal_sum,← sum_fiberwise_of_maps_to hm]
  refine congrArg (_ * ·) (sum_congr rfl fun r hr ↦ ?_)
  rw [Complex.ofReal_mul,lifted_sum ha hu (Nat.dvd_of_mem_divisors hr),mul_sum]
  exact sum_congr rfl fun χ hχ ↦ by rw [(mem_filter.mp hχ).2,unitTerm,mul_assoc]

theorem cond_zero [NeZero q] (ha : q.Coprime a.natAbs) (hu : ¬(m*n).Coprime q) (V : ℝ) :
    condKernel q a V m n = 0 := by
  rw [cond_high (unit_int ha)]
  simp only [unitTerm_zero a hu,sum_const_zero,zero_div]

theorem kernel_zero [NeZero q] (ha : q.Coprime a.natAbs) (hn : ¬n.Coprime q) (m : ℕ) (V : ℝ) :
    kernel q a V V m n = 0 := by
  have hh : ¬(m*n).Coprime q := fun h ↦ hn (Nat.coprime_mul_iff_left.mp h).2
  rw [kernel,cond_zero ha hh,denKernel,ite_eq_right hn,sub_zero]

theorem totient_cost (hq : 0 < q) :
    (q:ℝ) ≤ q.divisors.card * (q.totient:ℝ) := by
  have h : q ≤ q.divisors.card * q.totient := by
    refine (Nat.sum_totient _).symm.le.trans ?_
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun d hd ↦ Nat.le_of_dvd (Nat.totient_pos.mpr hq)
      (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
  exact_mod_cast h

end
end
end ConductorCutoffs.Signs
