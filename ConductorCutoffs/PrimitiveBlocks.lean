module

public import ConductorCutoffs.PrimitiveCorrelation

/-! # Cumulative and exact additive contributions to (m-cancel) -/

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

def additiveSide (q : ℕ) (a : ℤ) (m d n : ℕ) := addBlock q (offset q a m n) d

theorem principal_eq [NeZero d] (ha : d.Coprime a.natAbs) (hu : (m*n).Coprime d) :
    principal a d.divisors m n = if (a:ZMod d) = ↑(m*n) then (d.totient:ℂ) else 0 := by
  have hm (χ : DC d) (_ : χ ∈ univ) : χ.conductor ∈ d.divisors :=
    Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne _⟩
  rw [← unit_sum (unit_int ha),← sum_fiberwise_of_maps_to hm]
  exact sum_congr rfl fun _ h ↦ lifted_sum ha hu (Nat.dvd_of_mem_divisors h)

theorem additive_total [NeZero q] (ha : q.Coprime a.natAbs) (hd : d ∣ q)
    (hn : n.Coprime q) (m : ℕ) :
    ∑ e ∈ d.divisors, additiveSide q a m e n =
      if m.Coprime d then (d:ℂ)/d.totient * principal a d.divisors m n else 0 := by
  have hp := Nat.pos_of_dvd_of_pos hd (NeZero.pos _)
  let : NeZero d := ⟨hp.ne'⟩
  have hv := Nat.totient_pos.mpr hp
  have hu := ha.of_dvd_left hd
  unfold additiveSide
  rw [add_cumulative (NeZero.pos q) hd]
  have he := offset_dvd hn hd a m
  by_cases hm : m.Coprime d
  · rw [ite_eq_left hm,principal_eq hu (hm.mul_left (hn.of_dvd_right hd))]
    by_cases h : (d:ℤ) ∣ offset q a m n
    · rw [ite_eq_left h,ite_eq_left (he.mp h),div_mul_cancel₀ _ (by positivity)]
    rw [ite_eq_right h,ite_eq_right (mt he.mpr h),mul_zero]
  have hx : ¬(d:ℤ) ∣ offset q a m n := by
    intro ht
    have hh := unit_int hu
    rw [he.mp ht] at hh
    exact hm (Nat.coprime_mul_iff_left.mp ((ZMod.isUnit_iff_coprime _ _).mp hh)).1
  rw [ite_eq_right hm,ite_eq_right hx]

def contribution (a : ℤ) (q f m d : ℕ) :=
  corr a q f m (additiveSide q a m d)

theorem contributions [NeZero q] (hf : 0 < f) (ha : q.Coprime a.natAbs) (hb : f.Coprime a.natAbs)
    (hd : d ∣ q) (m : ℕ) :
    ∑ e ∈ d.divisors, contribution a q f m e =
      if m.Coprime d ∧ f ∣ d then (d:ℂ)/d.totient * ↑(target q f f) else 0 := by
  have hp := Nat.pos_of_dvd_of_pos hd (NeZero.pos q)
  unfold contribution
  rw [← corr_sum]
  refine Eq.trans (corr_congr fun n hn ↦ additive_total ha hd hn m) ?_
  by_cases hm : m.Coprime d
  · simp only [ite_eq_left hm,and_iff_right hm]
    rw [corr_mul,corr_principal (NeZero.pos _) hf _
      (fun r hr ↦ (Nat.dvd_of_mem_divisors hr).trans hd) ha hb]
    have he : f ∈ d.divisors ∧ m.Coprime f ↔ f ∣ d :=
      ⟨fun h ↦ Nat.dvd_of_mem_divisors h.1,fun h ↦ ⟨Nat.mem_divisors.mpr ⟨h,hp.ne'⟩,
        hm.of_dvd_right h⟩⟩
    simp only [he,mul_ite,mul_zero]
  simp only [hm,ite_false,false_and,corr_zero]

theorem contribution_vanish [NeZero q] (hf : 0 < f) (ha : q.Coprime a.natAbs)
    (hb : f.Coprime a.natAbs) (hd : d ∣ q) (hn : ¬ f ∣ d) (m : ℕ) :
    contribution a q f m d = 0 := by
  refine divisor_profile (Nat.pos_of_dvd_of_pos hd (NeZero.pos q))
    (a := contribution a q f m) (b := fun _ ↦ 0) ?_ d (dvd_refl _)
  intro e he
  rw [contributions hf ha hb (he.trans hd),ite_eq_right (fun h ↦ hn (h.2.trans he)),sum_const_zero]

theorem contribution_low [NeZero q] (hf : 0 < f) (ha : q.Coprime a.natAbs)
    (hb : f.Coprime a.natAbs) (hv : V/2 < f) (ht : (f:ℝ) ≤ V) (m : ℕ) :
    ∑ d ∈ low q V, contribution a q f m d =
      if f ∣ q ∧ m.Coprime f then (f:ℂ)/f.totient * ↑(target q f f) else 0 := by
  by_cases hd : f ∣ q
  · have hs : f.divisors ⊆ low q V := by
      intro d h
      exact mem_low.mpr ⟨Nat.mem_divisors.mpr
        ⟨(Nat.dvd_of_mem_divisors h).trans hd,NeZero.ne _⟩,
        (Nat.cast_le.mpr (Nat.divisor_le h)).trans ht⟩
    rw [← sum_subset hs (f := contribution a q f m) (fun d h hn ↦ ?_),
      contributions hf ha hb hd]
    · simp [hd]
    refine contribution_vanish hf ha hb (low_dvd h) (fun H ↦ hn ?_) m
    obtain ⟨k,rfl⟩ := H
    have hu := (mem_low.mp h).2
    have hp := Nat.pos_of_dvd_of_pos (low_dvd h) (NeZero.pos _)
    have hh : k ≤ 1 := by
      by_contra! h'
      have hi : f*2 ≤ f*k := Nat.mul_le_mul_left _ h'
      have hj : (f:ℝ)*2 ≤ ((f*k:ℕ):ℝ) := by exact_mod_cast hi
      linarith
    have hs' : k = 1 := le_antisymm hh (Nat.pos_of_mul_pos_left hp)
    rw [hs',mul_one]
    exact Nat.mem_divisors_self _ hf.ne'
  rw [ite_eq_right (fun h ↦ hd h.1)]
  exact sum_eq_zero fun d h ↦ contribution_vanish hf ha hb (low_dvd h)
    (fun h' ↦ hd (h'.trans (low_dvd h))) m

end
end
end ConductorCutoffs.Signs
