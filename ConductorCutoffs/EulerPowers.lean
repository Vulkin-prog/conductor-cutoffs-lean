module

public import ConductorCutoffs.EulerPrices
public import ConductorCutoffs.EulerTail

/-! # Explicit control of all higher prime powers in the induced weights -/

namespace ConductorCutoffs.Euler
open Finset Filter Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open FreeNumerator

structure Conditions (A : ℕ → Prop) (W v Z : ℕ → ℝ) : Prop where
  closed : ∀ {q d : ℕ}, 0 < q → A q → d ∣ q → A d
  w : Tilt W
  tilt : Tilt v
  z : Tilt Z
  large : ∀ p : ℕ, p.Prime → 1 ≤ W p
  aux : ∀ p : ℕ, p.Prime → 1 ≤ Z p
  ratio : ∀ p : ℕ, p.Prime → W p * v p / p ≤ 3/4
  small : ∀ p : ℕ, p.Prime → (W p * v p / p)^2 ≤ 4/p

variable {W v Z : ℕ → ℝ} {a b p n : ℕ} {A : ℕ → Prop} [DecidablePred A]

theorem Conditions.higher (H : Conditions A W v Z) (hp : p.Prime) {k : ℕ} (hk : 2 ≤ k) :
    factor A W v Z (p^k) ≤ 2*((k:ℝ)+1)^2 * (W p * v p / p)^k := by
  have hw := H.w.pos hp.pos
  have hv := H.tilt.pos hp.pos
  have hz := H.z.pos hp.pos
  have hn := (Nat.cast_pos (α := ℝ)).mpr hp.pos
  rw [factor,E,prime_localCost hp (by omega),induced,Nat.cast_pow]
  split
  next ha =>
    rw [tilt_pow H.w hp.pos,tilt_pow H.tilt hp.pos,div_pow,mul_pow]
    have hj := J_bound H.w hp (H.large _ hp) k
    have hj' := (J_weight H.w).nn (pow_pos hp.pos k)
    have hZ : 1+(Z p)⁻¹ ≤ 2 := by linarith [(inv_le_one₀ hz).mpr (H.aux _ hp)]
    apply div_le_iff₀ (by positivity : 0 < (p:ℝ)^k) |>.mpr
    rw [mul_assoc (2*((k:ℝ)+1)^2),div_mul_cancel₀ _ (by positivity)]
    calc
      _ ≤ W p ^ k * ((k:ℝ)+1)^2 * v p ^ k * 2 := by gcongr
      _ = _ := by ring
  next => rw [zero_mul,zero_div]; positivity

theorem Conditions.factors (H : Conditions A W v Z) (hp : p.Prime) {k : ℕ} (hk : 0 < k) :
    (∑ e ∈ range (k+1), factor A W v Z (p^e)) ≤
      exp (factor A W v Z p + 1536/p) := by
  have hw := H.w.pos hp.pos
  have hv := H.tilt.pos hp.pos
  refine le_trans (local_tail (a := fun e ↦ factor A W v Z (p^e))
    (r := W p*v p/p) (C := factor A W v Z p) (by positivity) (H.ratio _ hp)
    (by simpa using factor_one A H.w H.tilt Z) (by simp) (fun _ he ↦ H.higher hp he) hk) ?_
  rw [exp_le_exp,show 1536/(p:ℝ) = 384*(4/(p:ℝ)) by ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (H.small _ hp) (by norm_num)) _

theorem Conditions.D₁_bound (H : Conditions A W v Z) (X : ℝ) :
    D₁ X (induced A W v) Z ≤
      exp (∑ p ∈ Nat.primesLE ⌊2*X⌋₊, (factor A W v Z p + 1536/p)) := by
  have hf := factor_weight H.closed H.w H.tilt H.z
  change ∑ n ∈ upto (2*X), factor A W v Z n ≤ _
  refine finite_majorant hf (factor_one A H.w H.tilt Z)
    (fun p hp ↦ add_nonneg (hf.nn (Nat.prime_of_mem_primesLE hp).pos) (by positivity))
    (fun n hn ↦ ⟨upto_pos hn,?_⟩) (fun _ _ hp _ hk ↦ H.factors hp hk)
  intro p hp
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (upto_pos hn)
    (Nat.dvd_of_mem_primeFactors hp)).trans (mem_Ioc.mp hn).2,Nat.prime_of_mem_primeFactors hp⟩

theorem Conditions.D₂_at (H : Conditions A W v Z) (hn : 0 < n) :
    D₂At (induced A W v) Z n ≤ exp (∑ p ∈ n.primeFactors, Z p * factor A W v Z p) := by
  have hf := factor_weight H.closed H.w H.tilt H.z
  have h1 : Z 1 * factor A W v Z 1 ≤ 1 := by rw [H.z.one,one_mul]; exact factor_one A H.w H.tilt Z
  have h := squarefree_sum ((weight_from_tilt H.z).mul hf) h1 hn
  simpa only [D₂At,factor,mul_div_assoc] using h

end
end
end ConductorCutoffs.Euler
