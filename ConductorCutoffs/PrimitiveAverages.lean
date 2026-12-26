module

public import ConductorCutoffs.PrimeResponse
public import ConductorCutoffs.ResonatorFactors

/-! # Mean, absolute mean and second moment on odd squarefree conductors -/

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

structure Good (a : ℤ) (d : ℕ) : Prop where
  sf : Squarefree d
  odd : Nat.Coprime 2 d
  unit : d.Coprime a.natAbs

theorem Good.down (hd : Good a d) (he : e ∣ d) : Good a e :=
  ⟨hd.sf.squarefree_of_dvd he,hd.odd.of_dvd_right he,hd.unit.of_dvd_left he⟩

theorem Good.mul (hd : Good a d) (he : Good a e) (h : d.Coprime e) : Good a (d*e) :=
  ⟨Nat.squarefree_mul_iff.mpr ⟨h,hd.sf,he.sf⟩,hd.odd.mul_right he.odd,
    hd.unit.mul_left he.unit⟩

theorem Good.pos (hd : Good a d) : 0 < d := Nat.pos_of_ne_zero hd.sf.ne_zero

theorem Good.prime (hd : Good a p) (hp : p.Prime) : 2 < p := by
  refine lt_of_le_of_ne hp.two_le fun he ↦ ?_
  exact Nat.prime_two.coprime_iff_not_dvd.mp hd.odd (dvd_of_eq he)

theorem Good.induction {T : ℕ → Prop} (hd : Good a d) (one : T 1)
    (prime : ∀ p : ℕ, Nat.Prime p → Good a p → T p)
    (mul : ∀ m n : ℕ, Good a m → Good a n → m.Coprime n → T m → T n → T (m*n)) :
    T d := by
  induction d using Nat.recOnMul with
  | zero => exact (hd.sf.ne_zero rfl).elim
  | one => exact one
  | prime p hp => exact prime p hp hd
  | mul m n hm hn =>
    have h₁ := hd.down (dvd_mul_right m n)
    have h₂ := hd.down (dvd_mul_left n m)
    exact mul _ _ h₁ h₂ (Nat.squarefree_mul_iff.mp hd.sf).1 (hm h₁) (hn h₂)

theorem Good.phi_pos (hd : Good a d) : 0 < phi d := by
  apply hd.induction
  · simp [phi]
  · intro p hp h
    rw [phi_prime hp]
    exact sub_pos.mpr (by exact_mod_cast h.prime hp)
  intro m n _ _ h hm hn
  rw [phi_mul h]
  exact mul_pos hm hn

theorem Good.mean (hd : Good a d) : avg d (U a d) = if d = 1 then 1 else 0 := by
  apply hd.induction
  · simp [avg,U_one]
  · intro p hp h
    rw [U_prime_mean hp h.unit,ite_eq_right hp.ne_one]
  intro m n h₁ h₂ h hm hn
  have he : U a (m*n) = fun z ↦ U a m z * U a n z := funext fun _ ↦ U_mul h
  rw [he,(U_cycle a m).avg_mul (U_cycle a n) h₁.pos h₂.pos h,hm,hn]
  simp [ite_and]
  split_ifs <;> simp_all

theorem Good.square (hd : Good a d) :
    avg d (fun n ↦ U a d n ^ 2) = (d.totient:ℝ)/d := by
  apply hd.induction
  · simp [avg,U_one]
  · exact fun p hp h ↦ U_prime_square hp h.unit (h.prime hp)
  intro m n h₁ h₂ h hm hn
  simp only [U_mul h,mul_pow]
  rw [(U_cycle a m).square.avg_mul (U_cycle a n).square h₁.pos h₂.pos h,hm,hn,
    Nat.totient_mul h,Nat.cast_mul,Nat.cast_mul,div_mul_div_comm]

theorem Good.absolute (hd : Good a d) :
    avg d (fun n ↦ |U a d n|) ≤ 2 ^ omega d / √(d:ℝ) := by
  apply hd.induction
  · simp [avg,U_one,omega]
  · intro p hp h
    simpa [omega,hp.primeFactors] using U_prime_bound hp h.unit
  intro m n h₁ h₂ h hm hn
  have he : omega (m*n) = omega m + omega n := by
    rw [omega,Nat.primeFactors_mul h₁.sf.ne_zero h₂.sf.ne_zero,
      card_union_of_disjoint ((Nat.disjoint_primeFactors h₁.sf.ne_zero h₂.sf.ne_zero).mpr h)]
    rfl
  simp only [U_mul h,abs_mul]
  rw [(U_cycle a m).abs.avg_mul (U_cycle a n).abs h₁.pos h₂.pos h,he,pow_add,Nat.cast_mul,
    sqrt_mul (Nat.cast_nonneg _),← div_mul_div_comm]
  exact mul_le_mul hm hn (div_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _))
    (by positivity)

end
end
end ConductorCutoffs.Signs
