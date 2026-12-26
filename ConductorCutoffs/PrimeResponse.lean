module

public import ConductorCutoffs.Cycles

/-! # The three values of the primitive kernel at a prime -/

namespace ConductorCutoffs.Signs
open Real Finset Filter ArithmeticFunction PrimeVariance
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {d e f g h j k l m n p q r x z : ℕ} {a : ℤ} {X Y M N V Q D : ℝ}
open FreeNumerator
variable {F G : ℕ → ℝ}

theorem phi_prime (hp : p.Prime) : phi p = (p:ℝ)-2 := by rw [phi,phiStar_prime hp];push_cast;rfl

theorem R_one (a : ℤ) (n : ℕ) : R a 1 n = 1 := by
  simp [R_divisors,Subsingleton.elim (a : ZMod 1) (n:ZMod 1)]

theorem U_one (a : ℤ) (n : ℕ) : U a 1 n = 1 := by
  simp [U,R_one,phi]

theorem R_prime (hp : p.Prime) (a : ℤ) (n : ℕ) :
    R a p n = if (n:ZMod p) = 0 then 0 else
      if (a:ZMod p) = n then (p:ℝ)-2 else -1 := by
  have hc : n.Coprime p ↔ (n:ZMod p) ≠ 0 := by
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,Ne,ZMod.natCast_eq_zero_iff]
  rw [R_divisors,hp.divisors,sum_insert (by simpa using hp.ne_one.symm),sum_singleton]
  simp only [hc,Subsingleton.elim (a : ZMod 1) (n:ZMod 1),ite_true,Nat.div_one,
    Nat.div_self hp.pos,moebius_apply_prime hp,moebius_apply_one,Nat.totient_one,
    Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le]
  by_cases hh : (n:ZMod p) = 0
  · simp [hh]
  simp only [hh,ne_eq,not_false_eq_true,ite_true,ite_false]
  split <;> push_cast <;> ring

theorem R_prime_sum (hp : p.Prime) (ha : p.Coprime a.natAbs) (F : ℝ → ℝ) :
    (∑ n ∈ range p, F (R a p n)) =
      F 0 + F (p-2) + ((p:ℝ)-2)*F (-1) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  have hv := (unit_int ha).ne_zero
  have he (z : ZMod p) : F (R a p z.val) =
      F (-1) + (if z = 0 then F 0-F (-1) else 0) +
        (if (a:ZMod p) = z then F (p-2)-F (-1) else 0) := by
    rw [R_prime hp,ZMod.natCast_zmod_val]
    by_cases hz : z = 0
    · simp [hz,hv]
    split_ifs <;> first | contradiction | ring
  rw [← FreeNumerator.sum_val]
  simp only [he,sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_ite_eq',
    sum_ite_eq,mem_univ,ite_true]
  ring

theorem U_prime_mean (hp : p.Prime) (ha : p.Coprime a.natAbs) :
    avg p (U a p) = 0 := by
  unfold avg U
  rw [← Finset.sum_div]
  have h := R_prime_sum hp ha id
  simp only [id] at h
  rw [h]
  ring

theorem U_prime_abs (hp : p.Prime) (ha : p.Coprime a.natAbs) :
    avg p (fun n ↦ |U a p n|) = 2*√(phi p)/p := by
  have hx : 0 ≤ (p:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast hp.two_le)
  simp only [avg,U,abs_div,abs_of_nonneg (sqrt_nonneg _),← Finset.sum_div]
  rw [R_prime_sum hp ha abs,phi_prime hp,abs_zero,abs_of_nonneg hx,abs_neg,abs_one]
  rw [show (0:ℝ)+(p-2)+(p-2)*1 = 2*(√((p:ℝ)-2))^2 by rw [sq_sqrt hx];ring]
  by_cases hh : √((p:ℝ)-2) = 0
  · simp [hh]
  rw [mul_div_assoc,sq, mul_div_cancel_right₀ _ hh]

theorem U_prime_square (hp : p.Prime) (ha : p.Coprime a.natAbs) (hh : 2 < p) :
    avg p (fun n ↦ U a p n ^ 2) = (p.totient:ℝ)/p := by
  have hx : 0 < (p:ℝ)-2 := sub_pos.mpr (by exact_mod_cast hh)
  simp only [avg,U,div_pow,sq_sqrt (phi_nn _),← Finset.sum_div]
  rw [R_prime_sum hp ha (fun x ↦ x^2),phi_prime hp,Nat.totient_prime hp,
    Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  congr 1
  rw [div_eq_iff hx.ne']
  ring

theorem U_prime_bound (hp : p.Prime) (ha : p.Coprime a.natAbs) :
    avg p (fun n ↦ |U a p n|) ≤ 2/√(p:ℝ) := by
  rw [U_prime_abs hp ha,phi_prime hp]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (sub_le_self (p:ℝ) (by norm_num : (0:ℝ) ≤ 2))) two_pos.le)
    (Nat.cast_nonneg _)).trans_eq ?_
  have h₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [div_eq_div_iff h₀.ne' (sqrt_pos_of_pos h₀).ne',mul_assoc,mul_self_sqrt h₀.le]

end
end
end ConductorCutoffs.Signs
