module

public import ConductorCutoffs.Cycles

/-! # Orthogonality of primitive responses at a common multiple -/

namespace ConductorCutoffs.Signs
open Real Finset Filter ArithmeticFunction PrimeVariance
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {d e f g j k l m n p q r x z : ℕ} {a : ℤ} {X Y M N V Q D : ℝ}
open FreeNumerator
variable {F G : ℕ → ℝ}

theorem character_inner [NeZero q] (χ ψ : DC q) :
    ∑ i : ZMod q, conj (χ i) * ψ i = if χ = ψ then (q.totient:ℂ) else 0 := by
  have he (i : ZMod q) : conj (χ i) * ψ i = (χ⁻¹ * ψ) i := by
    rw [MulChar.mul_apply,← MulChar.star_apply',RCLike.star_def]
  simp only [he]
  split
  next h => rw [h,inv_mul_cancel,MulChar.sum_one_eq_card_units,ZMod.card_units_eq_totient]
  next h => exact MulChar.sum_eq_zero_of_ne_one (mt inv_mul_eq_one.mp h)

theorem unitTerm_inner [NeZero q] (ha : q.Coprime a.natAbs) (χ ψ : DC q) :
    ∑ n ∈ Finset.range q, conj (unitTerm a n χ) * unitTerm a n ψ =
      if χ = ψ then (q.totient:ℂ) else 0 := by
  have ht := unit_int ha
  have he (i : ZMod q) : conj (unitTerm a i.val χ) * unitTerm a i.val ψ =
      (conj (ψ a) * χ a) * (conj (χ i)*ψ i) := by
    simp only [unitTerm,ZMod.natCast_zmod_val,map_mul,starRingEnd_self_apply]
    ring
  rw [← FreeNumerator.sum_val]
  simp only [he,← mul_sum,character_inner]
  split
  next h =>
    subst χ
    rw [Complex.conj_mul',show ‖ψ a‖ = 1 from ψ.unit_norm_eq_one ht.unit]
    simp
  next => rw [mul_zero]

theorem conductor_multiplicity [NeZero q] (hr : r ∣ q) :
    (((univ : Finset (DC q)).filter fun χ ↦ χ.conductor = r).card:ℝ) = phi r := by
  let : NeZero r := ⟨(Nat.pos_of_dvd_of_pos hr (NeZero.pos _)).ne'⟩
  rw [phi,phiStar_eq_card,Int.cast_natCast]
  simpa using sum_conductor hr (fun _ ↦ (1:ℝ))

theorem lifted_sum [NeZero q] (ha : q.Coprime a.natAbs) (hn : n.Coprime q) (hr : r ∣ q) :
    (R a r n:ℂ) = ∑ χ : DC q with χ.conductor = r, unitTerm a n χ := by
  let : NeZero r := ⟨(Nat.pos_of_dvd_of_pos hr (NeZero.pos _)).ne'⟩
  rw [R_gram (ha.of_dvd_left hr),sum_conductor hr]
  exact sum_congr rfl fun χ _ ↦ (unitTerm_inflate (unit_int ha) hn hr χ).symm

theorem unitTerm_zero (a : ℤ) (hn : ¬n.Coprime q) (χ : DC q) :
    unitTerm a n χ = 0 := by
  rw [unitTerm,χ.map_nonunit (mt (ZMod.isUnit_iff_coprime n q).mp hn),mul_zero]

theorem conductor_inner [NeZero q] (ha : q.Coprime a.natAbs) (hr : r ∣ q) (hf : f ∣ q) :
    (∑ n ∈ Finset.range q, if n.Coprime q then R a r n * R a f n else 0) =
      if r = f then (q.totient:ℝ)*phi f else 0 := by
  let t (r : ℕ) := (univ : Finset (DC q)).filter fun χ ↦ χ.conductor = r
  have he (n : ℕ) :
      ((if n.Coprime q then R a r n * R a f n else 0 : ℝ):ℂ) =
        conj (∑ χ ∈ t r, unitTerm a n χ) * ∑ ψ ∈ t f, unitTerm a n ψ := by
    by_cases hn : n.Coprime q
    · rw [ite_eq_left hn,Complex.ofReal_mul,← Complex.conj_ofReal (R a r n),
        lifted_sum ha hn hr,lifted_sum ha hn hf]
    · simp [hn,unitTerm_zero a hn]
  have hi (χ : DC q) (hχ : χ ∈ t r) :
      (∑ ψ ∈ t f, ∑ n ∈ Finset.range q, conj (unitTerm a n χ)*unitTerm a n ψ) =
        if r = f then (q.totient:ℂ) else 0 := by
    simp [unitTerm_inner ha,t,(mem_filter.mp hχ).2]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [he,map_sum,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  have ht : ((t r).card:ℝ) = phi r := conductor_multiplicity hr
  refine Eq.trans (sum_congr rfl fun χ hχ ↦ (sum_comm.trans (hi χ hχ))) ?_
  split
  next h =>
    subst f
    rw [sum_const,nsmul_eq_mul,Complex.ofReal_mul,Complex.ofReal_natCast,← ht,
      Complex.ofReal_natCast,mul_comm]
  next => simp

end
end
end ConductorCutoffs.Signs
