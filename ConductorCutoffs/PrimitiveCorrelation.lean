module

public import ConductorCutoffs.PrimitiveRR
public import ConductorCutoffs.KernelNonunit

/-! # Distribution of primitive coefficients including nonunit multipliers -/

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

theorem lift_unit [NeZero q] (hd : d ∣ q) (hm : m.Coprime d) :
    ∃ k : ℕ, k.Coprime q ∧ (k:ZMod d) = m := by
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective hd ((ZMod.isUnit_iff_coprime m d).mpr hm).unit
  refine ⟨u.val.val,(ZMod.isUnit_iff_coprime ..).mp ?_,?_⟩
  · rw [ZMod.natCast_zmod_val]
    exact u.isUnit
  rw [← ZMod.cast_natCast hd,ZMod.natCast_zmod_val,← ZMod.unitsMap_val hd,hu,IsUnit.unit_spec]

theorem joint_general (hq : 0 < q) (hf : 0 < f) (hr : r ∣ q)
    (ha : q.Coprime a.natAbs) (hb : f.Coprime a.natAbs) (m : ℕ) :
    avg (q.lcm f) (joint a q r f m) = if m.Coprime f then target q r f else 0 := by
  by_cases hm : m.Coprime f
  · rw [ite_eq_left hm]
    by_cases hr' : m.Coprime r
    · let : NeZero (q.lcm f) := ⟨(Nat.lcm_pos hq hf).ne'⟩
      have hd := Nat.lcm_dvd (hr.trans (Nat.dvd_lcm_left q f)) (Nat.dvd_lcm_right q f)
      obtain ⟨k,hk,h⟩ := lift_unit hd ((cop_lcm ..).mpr ⟨hr',hm⟩)
      have he : joint a q r f k = joint a q r f m := by
        funext n
        have h₀ := (ZMod.natCast_eq_natCast_iff ..).mp h
        have h₁ := R_cycle a r ((ZMod.natCast_eq_natCast_iff ..).mpr
          ((h₀.of_dvd (Nat.dvd_lcm_left ..)).mul_right n))
        have h₂ := R_cycle a f ((ZMod.natCast_eq_natCast_iff ..).mpr
          ((h₀.of_dvd (Nat.dvd_lcm_right ..)).mul_right n))
        simp only [joint,h₁,h₂]
      rw [← he,joint_avg hq hf hr ha hb (hk.of_dvd_right (Nat.dvd_lcm_left ..))]
    have hne : r ≠ f := by rintro rfl; contradiction
    have hu (n : ℕ) : ¬(m*n).Coprime r := fun h ↦ hr' (Nat.coprime_mul_iff_left.mp h).1
    simp [joint,R,hu,avg,target,hne]
  simp [hm,avg,joint_zero _ _ _ hm]

def corr (a : ℤ) (q f m : ℕ) (F : ℕ → ℂ) :=
  (∑ n ∈ Finset.range (q.lcm f), if n.Coprime q then (R a f (m*n):ℂ)* F n else 0) /
    ((q.lcm f:ℕ):ℂ)

theorem corr_congr {F G : ℕ → ℂ} (h : ∀ n : ℕ, n.Coprime q → F n = G n) :
    corr a q f m F = corr a q f m G := by
  unfold corr
  refine congrArg (· / _) (sum_congr rfl fun n _ ↦ ?_)
  split
  next hn => rw [h n hn]
  next => rfl

theorem corr_sum (a : ℤ) (q f m : ℕ) (s : Finset ℕ) (F : ℕ → ℕ → ℂ) :
    corr a q f m (fun n ↦ ∑ i ∈ s, F i n) = ∑ i ∈ s, corr a q f m (F i) := by
  simp only [corr,mul_sum,← Finset.sum_div]
  rw [sum_comm (s := s)]
  exact congrArg (· / _) (sum_congr rfl fun n _ ↦ by split <;> simp [*])

theorem corr_mul (a : ℤ) (q f m : ℕ) (z : ℂ) (F : ℕ → ℂ) :
    corr a q f m (fun n ↦ z * F n) = z * corr a q f m F := by
  simp only [corr,← mul_div_assoc,mul_sum,mul_ite,mul_zero]
  exact congrArg (· / _) (sum_congr rfl fun n _ ↦ by rw [mul_left_comm])

theorem corr_primitive (hq : 0 < q) (hf : 0 < f) (hr : r ∣ q)
    (ha : q.Coprime a.natAbs) (hb : f.Coprime a.natAbs) (m : ℕ) :
    corr a q f m (fun n ↦ R a r (m*n)) =
      (↑(if m.Coprime f then target q r f else 0 : ℝ):ℂ) := by
  rw [← joint_general hq hf hr ha hb m]
  simp only [corr,avg,joint,Complex.ofReal_div,Complex.ofReal_sum,apply_ite Complex.ofReal,
    Complex.ofReal_mul,Complex.ofReal_zero,Complex.ofReal_natCast,mul_comm (R a f _:ℂ)]

theorem corr_sub (a : ℤ) (q f m : ℕ) (F G : ℕ → ℂ) :
    corr a q f m (fun n ↦ F n - G n) = corr a q f m F - corr a q f m G := by
  simp only [corr,← sub_div,← sum_sub_distrib,mul_sub]
  exact congrArg (· / _) (sum_congr rfl fun n _ ↦ by split <;> simp [*])

theorem corr_zero (a : ℤ) (q f m : ℕ) : corr a q f m (fun _ ↦ 0) = 0 := by
  simp [corr]

def principal (a : ℤ) (s : Finset ℕ) (m n : ℕ) := ∑ r ∈ s, (R a r (m*n):ℂ)

theorem corr_principal (hq : 0 < q) (hf : 0 < f) (s : Finset ℕ) (hs : ∀ r ∈ s, r ∣ q)
    (ha : q.Coprime a.natAbs) (hb : f.Coprime a.natAbs) (m : ℕ) :
    corr a q f m (principal a s m) =
      if f ∈ s ∧ m.Coprime f then (↑(target q f f):ℂ) else 0 := by
  unfold principal
  rw [corr_sum]
  refine Eq.trans (sum_congr rfl (fun r hr ↦ corr_primitive hq hf (hs r hr) ha hb m)) ?_
  by_cases hm : m.Coprime f
  · simp only [ite_eq_left hm,and_iff_left hm,target,ite_true,apply_ite Complex.ofReal,
      Complex.ofReal_zero,sum_ite_eq']
  simp [hm]

end
end
end ConductorCutoffs.Signs
