module

public import ConductorCutoffs.SignConductors

/-! # Bounding the number of large primes in the exceptional residue class -/

namespace ConductorCutoffs.Signs
open Real Finset Filter ArithmeticFunction PrimeVariance
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {d e f g j k l m n p q r x z : ℕ} {a : ℤ} {X Y M N V Q D : ℝ}
open FreeNumerator Resonator Primes
variable {F G : ℕ → ℝ} {y B θ σ η K c A r' : ℝ} {s : Finset ℕ} {γ : ℕ → ℝ}
variable {ι : Type*} {P : Classes ι}
variable {L T : Finset ℕ} {u v w δ ε ρ κ : ℝ} {a₀ : ℕ}
variable {b : System y} {ξ : ℝ}

namespace Frame

variable (h : Frame P θ κ c b)

include h

theorem difference (hm : m ∈ box b.M) (hn : n ∈ box b.N) :
    0 < (b.a-(m*n:ℕ)).natAbs ∧ ((b.a-(m*n:ℕ)).natAbs:ℝ) ≤ exp (6*y) := by
  have hp := h.yp
  have hv := h.ypos
  have hu : (b.a.natAbs:ℝ) < m :=
    h.small.trans_lt ((show y < exp y by linarith [add_one_le_exp y]).trans_le h.middle
      |>.trans ((mem_box h.mp.le).mp hm).1)
  have hc : b.a.natAbs < m*n :=
    (show b.a.natAbs < m by exact_mod_cast hu).trans_le (Nat.le_mul_of_pos_right _ (pos_box hn))
  constructor
  · rw [Int.natAbs_pos,sub_ne_zero]
    exact fun he ↦ hc.ne (by rw [he,Int.natAbs_natCast])
  have he : b.N = exp (2*y) := by rw [System.N,two_mul,exp_add,sq]
  have hM := (le_box h.mp.le hm).trans (mul_le_mul_of_nonneg_left h.top two_pos.le)
  have hN := le_box h.np.le hn
  rw [he] at hN
  have hw : (m:ℝ)*n ≤ 4*exp (4*y) := by
    refine (mul_le_mul hM hN (by positivity) (by positivity)).trans_eq ?_
    rw [show 4*y=2*y+2*y by ring,exp_add]; ring
  have hh : ((b.a-(m*n:ℕ)).natAbs:ℝ) ≤ b.a.natAbs + (m:ℝ)*n := by
    exact_mod_cast (show (b.a-(m*n:ℕ)).natAbs ≤ b.a.natAbs + m*n from
      by simpa only [Int.natAbs_natCast] using Int.natAbs_sub_le b.a ((m*n:ℕ):ℤ))
  rw [show 6*y=4*y+2*y by ring,exp_add]
  have h₀ : 5 ≤ exp (2*y) := by linarith [add_one_le_exp (2*y)]
  have he' : (b.a.natAbs:ℝ) ≤ exp (4*y) := h.small.trans (by linarith [add_one_le_exp (4*y)])
  linarith [mul_le_mul_of_nonneg_left h₀ (exp_pos (4*y)).le]

theorem hits (hm : m ∈ box b.M) (hn : n ∈ box b.N)
    (ht : exp ((1-θ)/2*y) ≤ 3/5*exp ((1-θ)*y)) :
    ((b.L.filter (fun l ↦ (b.a:ZMod l) = ↑(m*n:ℕ))).card:ℝ) ≤ 12/(1-θ) := by
  let z := (b.a-(m*n:ℕ)).natAbs
  obtain ⟨hz,hz'⟩ := h.difference hm hn
  have hh := sub_pos.mpr h.theta
  have hp := h.yp
  have h₀ : 0 < (1-θ)/2*y := by positivity
  have he : ((b.L.filter (fun l ↦ (b.a:ZMod l) = ↑(m*n:ℕ))).card:ℝ) *
      ((1-θ)/2*y) ≤ log (z:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const,← Euler.log_factorization hz]
    refine le_trans (sum_le_sum (g := fun l ↦ (z.factorization l:ℝ)*log (l:ℝ)) ?_)
      (sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos))))
    · intro l hl
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hl
      have hd : l ∣ z := sub_dvd_iff.mpr (by rw [Int.cast_natCast];exact h₂)
      have h₃ := h.supply l h₁
      have h₄ := ht.trans ((mul_le_mul_of_nonneg_left h.exp_le
        (by norm_num : (0:ℝ) ≤ 3/5)).trans h₃.2.2.1)
      have hv := (le_log_iff_exp_le (by exact_mod_cast h₃.1.pos : (0:ℝ) < l)).mpr h₄
      exact hv.trans (le_mul_of_one_le_left (h₀.le.trans hv) (by
        exact_mod_cast (Nat.Prime.factorization_pos_of_dvd h₃.1 hz.ne' hd)))
    intro l hl
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hl
    exact Nat.mem_primeFactors.mpr ⟨(h.supply l h₁).1,sub_dvd_iff.mpr
      (by rw [Int.cast_natCast];exact h₂),hz.ne'⟩
  have hlog := (log_le_iff_le_exp (by exact_mod_cast hz :
    (0:ℝ) < (b.a-(m*n:ℕ)).natAbs)).mpr hz'
  rw [le_div_iff₀ hh]
  apply le_of_mul_le_mul_right _ hp
  linarith [he.trans hlog]

end Frame

end
end
end ConductorCutoffs.Signs
