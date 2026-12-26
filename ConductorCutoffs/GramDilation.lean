module

public import ConductorCutoffs.PrimeReservoir
public import ConductorCutoffs.ProfileSelection

/-! # Dilation preserves the GCD form and the Rayleigh quotient -/

namespace ConductorCutoffs.Gram
open Real Finset Filter ArithmeticFunction Primes Profiles Resonator Cells
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} {P : Classes ι} {ν : Profile ι} {O : Set (Profile ι)}
variable {m n p q k : ℕ} {a s : Finset ℕ} {x : ℕ → ℝ} {y B θ σ η r K D : ℝ} {A : ℕ → Prop}

theorem kernel_mul (hk : 0 < k) (m n : ℕ) : gcdKernel (m*k) (n*k) = gcdKernel m n := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  rw [gcdKernel,gcdKernel,mul_comm m,mul_comm n,Nat.gcd_mul_left]
  push_cast
  rw [mul_mul_mul_comm (k:ℝ) m k n,← sq,sqrt_mul (sq_nonneg _),sqrt_sq hp.le,
    mul_div_mul_left _ _ hp.ne']

theorem pushed (hk : 0 < k) (a : Finset ℕ) (x : ℕ → ℝ) :
    form (a.image (·*k)) (fun n ↦ x (n/k)) = form a x ∧
    energy (a.image (·*k)) (fun n ↦ x (n/k)) = energy a x := by
  have hi : Set.InjOn (· * k) (a : Set ℕ) := fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_right hk h
  constructor
  · rw [form,form,bilinear,bilinear,sum_image hi]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [sum_image hi]
    exact sum_congr rfl fun n _ ↦ by rw [Nat.mul_div_cancel _ hk,Nat.mul_div_cancel _ hk,
      kernel_mul hk]
  rw [energy,energy,sum_image hi]
  exact sum_congr rfl fun n _ ↦ by rw [Nat.mul_div_cancel _ hk]

theorem dilation (hk : 0 < k) (ha : a.image (·*k) ⊆ s) (h : Range s m)
    (hx : energy a x ≤ 1) : form a x ≤ spectral s := by
  obtain ⟨he,hf⟩ := pushed hk a x
  rw [← he]
  exact (spectral_lower ..).trans ((mul_le_of_le_one_right (spectral_nn _) (hf.trans_le hx)).trans
    (spectral_mono (h.subset ha) ha))

theorem dyad (hD : 1 ≤ D) (hn : D ≤ n) (hn' : (n:ℝ) < 4*D/3)
    (hl : (3/5:ℝ) * (exp y / D) < k) (hu : (k:ℝ) ≤ 7/10 * (exp y/D)) :
    ((n*k:ℕ):ℝ) ≤ exp y ∧ exp y/2 < ((n*k:ℕ):ℝ) := by
  have hd := zero_lt_one.trans_le hD
  have hp := exp_pos y
  have hv := hd.trans_le hn
  rw [Nat.cast_mul]
  constructor
  · refine (mul_le_mul hn'.le hu (by positivity) (by positivity)).trans ?_
    rw [show 4*D/3*(7/10*(exp y/D))=14/15*exp y by field_simp;ring]
    linarith
  refine lt_trans ?_ (mul_lt_mul_of_pos_left hl hv)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hn (by positivity))
  rw [show D*(3/5*(exp y/D))=3/5*exp y by field_simp]
  linarith

end
end
end ConductorCutoffs.Gram
