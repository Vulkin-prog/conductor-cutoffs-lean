module

public import ConductorCutoffs.KernelUnit

/-! # The additive low blocks at a nonunit and the global kernel bound -/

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

theorem additive_bound (hq : 0 < q) (hd : d ∣ q) (z : ℤ) :
    ‖addBlock q z d‖ ≤ (d:ℝ) := by
  have he : (Finset.range q).filter (fun k ↦ reducedDen q k = d) ⊆
      (Finset.range q).filter fun k ↦ q/d ∣ k := by
    intro k hk
    obtain ⟨hl,hh⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hl,(reducedDen_iff hq hd k).mp (dvd_of_eq hh)⟩
  refine (norm_sum_le ..).trans ((sum_le_sum_of_subset_of_nonneg he
    (fun _ _ _ ↦ norm_nonneg _)).trans_eq ?_)
  rw [sum_multiples_range hq (Nat.div_dvd_of_dvd hd),Nat.div_div_self hd hq.ne']
  simp [additiveTerm,PrimeVariance.phase_norm]

theorem additive_low (hq : 0 < q) (ha : q.Coprime a.natAbs) (hn : n.Coprime q)
    (hm : ¬m.Coprime q) (V : ℝ) :
    -(∑ k ∈ Finset.range q with V < (reducedDen q k:ℝ), additiveTerm q (offset q a m n) k) =
      ∑ d ∈ low q V, addBlock q (offset q a m n) d := by
  have he : ¬(q:ℤ) ∣ offset q a m n := by
    rw [offset_dvd hn (dvd_refl q)]
    intro hh
    have hu := unit_int ha
    rw [hh] at hu
    exact hm (Nat.coprime_mul_iff_left.mp ((ZMod.isUnit_iff_coprime _ _).mp hu)).1
  have hs := sum_filter_add_sum_filter_not q.divisors (fun d ↦ V < (d:ℝ))
    (addBlock q (offset q a m n))
  simp only [not_lt,add_above hq,add_cumulative hq (dvd_refl q),ite_eq_right he] at hs
  exact (neg_eq_of_add_eq_zero_right hs)

theorem nonunit_kernel [NeZero q] (ha : q.Coprime a.natAbs) (hm : ¬m.Coprime q)
    (n : ℕ) (hV : 0 ≤ V) :
    ‖kernel q a V V m n‖ ≤ (q.divisors.card:ℝ) * V / q := by
  by_cases hn : n.Coprime q
  · have hh : ¬(m*n).Coprime q := fun h ↦ hm (Nat.coprime_mul_iff_left.mp h).1
    rw [kernel,cond_zero ha hh,denKernel,ite_eq_left hn,zero_sub,← neg_div,
      additive_low (NeZero.pos _) ha hn hm,norm_div,Complex.norm_natCast]
    refine div_le_div_of_nonneg_right ((norm_sum_le ..).trans ?_) (by positivity)
    calc
      _ ≤ ∑ _ ∈ low q V, V := sum_le_sum fun d hd ↦
        (additive_bound (NeZero.pos _) (low_dvd hd) _).trans (mem_low.mp hd).2
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le ..)) hV
  rw [kernel_zero ha hn,norm_zero]
  positivity

theorem kernel_bound [NeZero q] (ha : q.Coprime a.natAbs) (m n : ℕ) (V : ℝ) :
    ‖kernel q a V V m n‖ ≤ 2 := by
  have hq := NeZero.pos q
  have hp := Nat.totient_pos.mpr hq
  have hh : ‖condKernel q a V m n‖ ≤ 1 := by
    have hu (χ : DC q) : ‖unitTerm a (m*n) χ‖ ≤ 1 := by
      rw [unitTerm,norm_mul,Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (χ.norm_le_one _)
    rw [cond_high (unit_int ha),norm_div,Complex.norm_natCast,div_le_one (by positivity)]
    refine (norm_sum_le ..).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ ↦ norm_nonneg _)).trans ?_)
    have hc := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    rw [Nat.card_eq_fintype_card] at hc
    simpa [DC,hc] using sum_le_sum (s := univ) (fun χ _ ↦ hu χ)
  have he : ‖denKernel q a V m n‖ ≤ 1 := by
    rw [denKernel]
    split
    · rw [norm_div,Complex.norm_natCast,div_le_one (by positivity)]
      refine (norm_sum_le ..).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ ↦ norm_nonneg _)).trans_eq ?_)
      simp [additiveTerm,PrimeVariance.phase_norm]
    simp
  exact (norm_sub_le ..).trans (by linarith)

end
end
end ConductorCutoffs.Signs
