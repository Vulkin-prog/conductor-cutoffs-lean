module

public import ConductorCutoffs.PrimeReservoir

/-! # The extra mass of the prime extension and the dilating prime -/

namespace ConductorCutoffs.Primes
open MeasureTheory Real Filter Finset
open scoped ENNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open ArithmeticFunction Resonator Profiles
variable {ι : Type*} {P : Classes ι} {b x y z u' v t A B C D θ σ δ η ε : ℝ} {m n p q : ℕ}

theorem scale_lower (hd : 0 < D) (hD : D ≤ exp (θ*y)) (hk : 0 < x) (hk' : x ≤ C) :
    exp ((1-θ)*y)/C ≤ exp y / D / x := by
  rw [sub_mul,one_mul,exp_sub]
  exact (div_le_div_of_nonneg_left (by positivity) hk hk').trans
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (exp_pos _).le hd hD) hk.le)

theorem scale_upper (hD : 1 ≤ D) (hk : 1 ≤ x) : exp y/D/x ≤ exp (1*y) := by
  rw [one_mul]
  exact (div_le_self (by have := zero_lt_one.trans_le hD; positivity) hk).trans
    (div_le_self (exp_pos _).le hD)

theorem last_prime [Nonempty ι] (P : Classes ι) (hθ : θ < 1) (hC : 0 < C) (B : ℝ) :
    ∀ᶠ y : ℝ in atTop, ∀ {D : ℝ} {k : ℕ}, 1 ≤ D → D ≤ exp (θ*y) → 0 < k → (k:ℝ) ≤ C →
      ∃ p : ℕ, Nat.Prime p ∧ P.admissible p ∧ y^B < p ∧
        3/5*(exp y / D) < ((k*p:ℕ):ℝ) ∧ ((k*p:ℕ):ℝ) ≤ 7/10*(exp y / D) := by
  let j : ι := Classical.arbitrary _
  have hd := sub_pos.mpr hθ
  have hu : (0:ℝ) < 3/5 := by norm_num
  have hl := (P.density j).exists_prime (P.pos j) hu (by norm_num : (3/5:ℝ) < 7/10)
  filter_upwards [over_exp hl hd hC,power_small B hd hu hC]
    with y hy hh D k hD ht hk hk'
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hx := scale_lower (zero_lt_one.trans_le hD) ht hp hk'
  obtain ⟨p,hp',ha,hb⟩ := hy _ hx
  have hpr := P.prime j p hp'
  refine ⟨p,hpr,(P.prime_iff hpr).mpr ⟨j,hp'⟩,
    (hh.trans_le (mul_le_mul_of_nonneg_left hx hu.le)).trans ha,?_⟩
  rw [Nat.cast_mul,mul_comm (k:ℝ)]
  rw [← mul_div_assoc,div_lt_iff₀ hp] at ha
  rw [← mul_div_assoc,le_div_iff₀ hp] at hb
  exact ⟨ha,hb⟩

theorem small_mass [Fintype ι] (hn : Squarefree n) (ha : P.admissible n) :
    mass (emp P y n) ≤ omega n / S y^2 := by
  rw [mass_emp P ha]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have he : (omega n:ℝ) = ∑ _p ∈ n.primeFactors, (1:ℝ) := by simp [omega]
  rw [he]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun p _ _ ↦ Nat.cast_nonneg (n.factorization p))) ?_
  exact sum_le_sum fun p hp ↦ by
    rw [Nat.factorization_eq_one_of_squarefree hn (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp),Nat.cast_one]

theorem omega_mul_le (hm : 0 < m) (hn : 0 < n) :
    omega (m*n) ≤ omega m + omega n := by
  rw [omega,Nat.primeFactors_mul hm.ne' hn.ne']
  exact card_union_le ..

theorem omega_prime (hp : p.Prime) : omega p = 1 := by simp [omega,hp.primeFactors]

theorem tiny (he : 0 < η) : ∀ᶠ y : ℝ in atTop, (2:ℝ) / S y^2 ≤ η := by
  filter_upwards [eventually_gt_atTop 1,S_top.eventually (eventually_ge_atTop (√(2/η)))]
    with y hy hh
  have hp := S_pos hy
  rw [div_le_iff₀ (sq_pos_of_pos hp),mul_comm,← div_le_iff₀ he]
  exact (sqrt_le_iff.mp hh).2

end
end
end ConductorCutoffs.Primes
