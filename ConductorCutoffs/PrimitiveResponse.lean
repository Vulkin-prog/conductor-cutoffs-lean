module

public import ConductorCutoffs.Law
public import PrimeVariance.Conductors
public import PrimeVariance.Count

/-! # The real primitive character sum in a fixed class -/

namespace ConductorCutoffs.Signs
open Real Finset Filter ArithmeticFunction PrimeVariance
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {d e f g h j k l m n p q r x z : ℕ} {a : ℤ} {X Y M N V Q D : ℝ}

def phi (d : ℕ) := (phiStar d : ℝ)

def mask (z : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun h ↦ if h ∣ z then (h.totient : ℤ) else 0, by simp⟩

def R (a : ℤ) (d n : ℕ) : ℝ :=
  if n.Coprime d then ((moebius * mask (a-n).natAbs) d : ℤ) else 0

def U (a : ℤ) (d n : ℕ) := R a d n / √(phi d)

theorem mask_mul (z : ℕ) : (mask z).IsMultiplicative := by
  refine ⟨by simp [mask],fun {m n} h ↦ ?_⟩
  have he : m*n ∣ z ↔ m ∣ z ∧ n ∣ z :=
    ⟨fun hh ↦ ⟨dvd_of_mul_right_dvd hh,dvd_of_mul_left_dvd hh⟩,
      fun hh ↦ h.mul_dvd_of_dvd_of_dvd hh.1 hh.2⟩
  simp only [mask,coe_mk,he,Nat.totient_mul h, Nat.cast_mul]
  split_ifs <;> simp_all

theorem phi_mul (h : d.Coprime e) : phi (d*e) = phi d * phi e := by
  rw [phi,phiStar_multiplicative.map_mul_of_coprime h,Int.cast_mul]
  rfl

theorem phi_nn (n : ℕ) : 0 ≤ phi n := by
  by_cases hn : n = 0
  · simp [hn,phi]
  let : NeZero n := ⟨hn⟩
  rw [phi,phiStar_eq_card,Int.cast_natCast]
  positivity

theorem R_mul (h : d.Coprime e) : R a (d*e) n = R a d n * R a e n := by
  simp only [R,Nat.coprime_mul_iff_right,
    (isMultiplicative_moebius.mul (mask_mul _)).map_mul_of_coprime h,Int.cast_mul]
  split_ifs <;> simp_all

theorem U_mul (h : d.Coprime e) : U a (d*e) n = U a d n * U a e n := by
  rw [U,U,U,R_mul h,phi_mul h,sqrt_mul (phi_nn _),div_mul_div_comm]

theorem R_divisors (a : ℤ) (d n : ℕ) :
    R a d n = if n.Coprime d then ∑ h ∈ d.divisors, (moebius (d/h) : ℝ) *
      (if (a : ZMod h) = n then (h.totient:ℝ) else 0) else 0 := by
  have he (h : ℕ) : h ∣ (a-n).natAbs ↔ (a : ZMod h) = n := by
    rw [sub_dvd_iff,Int.cast_natCast]
  rw [R,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal'
    (fun b h ↦ moebius b * mask (a-n).natAbs h)]
  simp [mask,he]

theorem R_gram [NeZero d] (ha : d.Coprime a.natAbs) (n : ℕ) :
    (R a d n : ℂ) = gram (primitive d) (a:ZMod d) n := by
  by_cases hn : n.Coprime d
  · have hh := gram_primitive (unit_int ha).unit ((ZMod.isUnit_iff_coprime n d).mpr hn).unit
    rw [R_divisors,ite_eq_left hn,Complex.ofReal_sum]
    simp only [IsUnit.unit_spec] at hh
    refine Eq.trans ?_ hh.symm
    refine sum_congr rfl fun h hh ↦ ?_
    have hd := Nat.dvd_of_mem_divisors hh
    simp only [ZMod.cast_intCast hd,ZMod.cast_natCast hd,Complex.ofReal_mul,
      Complex.ofReal_intCast,apply_ite Complex.ofReal,Complex.ofReal_natCast,Complex.ofReal_zero]
  rw [R,ite_eq_right hn,Complex.ofReal_zero,gram]
  symm
  exact sum_eq_zero fun χ _ ↦ by
    rw [χ.map_nonunit (not_iff_not.mpr (ZMod.isUnit_iff_coprime n d) |>.mpr hn),mul_zero]

end
end
end ConductorCutoffs.Signs
