module

public import ConductorCutoffs.LastPrimes
public import PrimeVariance.Divisors

/-! # Uniform estimates for rough squarefree conductors and their divisors -/

namespace ConductorCutoffs.Signs
open Real Finset Filter ArithmeticFunction PrimeVariance
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {d e f g h j k l m n p q r x z : ℕ} {a : ℤ} {X Y M N V Q D : ℝ}
open FreeNumerator Resonator Primes
variable {F G : ℕ → ℝ} {y B θ σ η K c A r' : ℝ} {s : Finset ℕ} {γ : ℕ → ℝ}
variable {ι : Type*} {P : Classes ι}
variable {L T : Finset ℕ} {u v w δ ε ρ κ : ℝ} {a₀ : ℕ}

def Rough (y : ℝ) (n : ℕ) := ∀ p ∈ n.primeFactors, y < p

theorem Rough.down (h : Rough y n) (hn : 0 < n) (hd : d ∣ n) : Rough y d :=
  fun _ hp ↦ h _ (Nat.primeFactors_mono hd hn.ne' hp)

theorem Rough.mul (hd : Rough y d) (he : Rough y e) (h₁ : 0 < d) (h₂ : 0 < e) :
    Rough y (d*e) := by
  intro p hp
  rw [Nat.primeFactors_mul h₁.ne' h₂.ne',mem_union] at hp
  exact hp.elim (hd p) (he p)

theorem Rough.prime (hp : p.Prime) (hu : y < p) : Rough y p := by
  simp [Rough,hp.primeFactors,hu]

theorem Rough.log_le (h : Rough y n) (hy : 1 < y) (hn : 0 < n) :
    omega n * log y ≤ log (n:ℝ) := by
  have he : Euler.large n y = n.primeFactors := filter_true_of_mem h
  simpa only [he,omega] using Euler.card_large hn hy

theorem Rough.pow_le (h : Rough y n) (hy : 1 < y) (hn : 0 < n)
    (hu : (n:ℝ) ≤ exp y) (hε : 0 < ε) (hl : Real.log 2/ε ≤ log y) :
    (2:ℝ)^omega n ≤ exp (ε*y) := by
  have hh := (h.log_le hy hn).trans ((log_le_iff_le_exp (by positivity)).mpr hu)
  rw [← log_le_iff_le_exp (by positivity),log_pow]
  exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hε).mp hl)
    (Nat.cast_nonneg (omega n))).trans (by linarith [mul_le_mul_of_nonneg_right hh hε.le])

theorem Good.phi_lower (hd : Good a d) (hr : Rough y d) (hy : 1 < y) :
    1-2*(omega d:ℝ)/y ≤ phi d/d := by
  have hp := zero_lt_one.trans hy
  refine hd.induction (T := fun n ↦ Rough y n → 1-2*(omega n:ℝ)/y ≤ phi n/n) ?_ ?_ ?_ hr
  · intro _
    simp [phi,omega]
  · intro p h₀ _ h
    have hh := h p (by simp [h₀.primeFactors])
    rw [omega_prime h₀,Nat.cast_one,mul_one,phi_prime h₀,sub_div,div_self (hp.trans hh).ne']
    exact sub_le_sub_left (div_le_div_of_nonneg_left two_pos.le hp hh.le) _
  intro m n hm hn hc h₁ h₂ h
  have hu := Nat.mul_pos hm.pos hn.pos
  have hv := h₁ (h.down hu (dvd_mul_right ..))
  have hw := h₂ (h.down hu (dvd_mul_left ..))
  have he : omega (m*n) = omega m + omega n := by
    rw [omega,Nat.primeFactors_mul hm.sf.ne_zero hn.sf.ne_zero,
      card_union_of_disjoint ((Nat.disjoint_primeFactors hm.sf.ne_zero hn.sf.ne_zero).mpr hc)]
    rfl
  rw [he,Nat.cast_add,phi_mul hc,Nat.cast_mul,← div_mul_div_comm]
  have hnn := div_nonneg (phi_nn m) (Nat.cast_nonneg (α := ℝ) m)
  by_cases hh : 0 ≤ 1 - 2*(omega n:ℝ)/y
  · refine le_trans ?_ (mul_le_mul hv hw hh hnn)
    have h₀ : 0 ≤ 2*(omega m:ℝ)/y := by positivity
    have h₃ : 0 ≤ 2*(omega n:ℝ)/y := by positivity
    rw [mul_add,add_div]
    linarith [mul_nonneg h₀ h₃]
  refine le_trans ?_ (mul_nonneg hnn (div_nonneg (phi_nn _) (Nat.cast_nonneg _)))
  rw [mul_add,add_div]
  linarith [show 0 ≤ 2*(omega m:ℝ)/y by positivity]

theorem Good.half (hd : Good a d) (hr : Rough y d) (hy : 1 < y) (hl : 4 ≤ log y)
    (hu : (d:ℝ) ≤ exp y) : (d:ℝ)/2 ≤ phi d := by
  have hv := (hr.log_le hy hd.pos).trans
    ((log_le_iff_le_exp (by exact_mod_cast hd.pos)).mpr hu)
  have he : 2*(omega d:ℝ)/y ≤ 1/2 := by
    rw [div_le_iff₀ (zero_lt_one.trans hy)]
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (omega d))]
  have hh := (show 1/2 ≤ 1-2*(omega d:ℝ)/y by linarith).trans (hd.phi_lower hr hy)
  linarith [(le_div_iff₀ (by exact_mod_cast hd.pos : (0:ℝ)<d)).mp hh]

theorem divisor_small (hε : 0 < ε) (hA : 0 < A) :
    ∀ᶠ y : ℝ in atTop, ∀ {n : ℕ}, 0 < n → (n:ℝ) ≤ exp (A*y) →
      (n.divisors.card:ℝ) ≤ exp (ε*y) := by
  obtain ⟨C,hC,H⟩ := PrimeVariance.divisor_bound (by positivity : 0 < ε/2/A)
  filter_upwards [const_small C (half_pos hε)] with y hy n hn hn'
  refine (H n hn.ne').trans ((mul_le_mul hy
    (rpow_le_rpow (by positivity) hn' (by positivity)) (by positivity) (exp_pos _).le).trans_eq ?_)
  rw [← exp_mul,← exp_add]
  congr 1
  field_simp
  ring

end
end
end ConductorCutoffs.Signs
