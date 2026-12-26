module

public import ConductorCutoffs.SieveWeights

/-! # Weighted induction from a primitive character

Use the Möbius expansion from FreeNumerator, keeping exactly the
squarefree factors. Weighted Cauchy–Schwarz costs a local Euler product
and a sum of squares with the completely multiplicative weight.
-/

namespace ConductorCutoffs.Sieve
open Finset FreeNumerator FreeNumerator.Conduct PrimeVariance
open ArithmeticFunction Real DirichletCharacter
open scoped Moebius Classical

@[expose] public section
noncomputable section

variable {W Z : ℕ → ℝ} {f q s : ℕ}

theorem weighted_sq {ι : Type*} (T : Finset ι) (V : ι → ℝ) (z : ι → ℂ)
    (hV : ∀ i ∈ T, 0 < V i) :
    ‖∑ i ∈ T, z i‖^2 ≤ (∑ i ∈ T, (V i)⁻¹) * ∑ i ∈ T, V i * ‖z i‖^2 := by
  let a i := (√(V i))⁻¹
  let b i := √(V i) * ‖z i‖
  have he (i) (hi : i ∈ T) : ‖z i‖ = a i * b i := by
    rw [show a i * b i = (√(V i))⁻¹ * (√(V i) * ‖z i‖) from rfl,
      inv_mul_cancel_left₀ (sqrt_pos_of_pos (hV i hi)).ne']
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
  rw [sum_congr rfl he]
  refine (sum_mul_sq_le_sq_mul_sq T a b).trans_eq (congrArg₂ (· * ·)
    (sum_congr rfl fun i hi ↦ ?_) (sum_congr rfl fun i hi ↦ ?_))
  · unfold a
    rw [inv_pow,sq_sqrt (hV i hi).le]
  · unfold b
    rw [mul_pow,sq_sqrt (hV i hi).le]

theorem weighted_mobius (hZ : Tilt Z) (hs : 0 < s) (z : ℕ → ℂ) :
    ‖∑ g ∈ s.divisors, (μ g:ℂ) * z g‖ ^ 2 ≤
      localCost Z s * ∑ g ∈ s.divisors with Squarefree g, Z g * ‖z g‖^2 := by
  have hp (g) (hg : g ∈ s.divisors.filter Squarefree) := hZ.pos
    (Nat.pos_of_mem_divisors (mem_filter.mp hg).1)
  have he : ∑ g ∈ s.divisors with Squarefree g, (μ g:ℂ) * z g =
      ∑ g ∈ s.divisors, (μ g:ℂ) * z g := by
    refine sum_filter_of_ne fun g _ hn ↦ ?_
    by_contra h
    simp [moebius_eq_zero_of_not_squarefree h] at hn
  rw [← he,localCost_eq hZ hs]
  refine (weighted_sq _ Z _ hp).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun g hg ↦ ?_) (sum_nonneg fun g hg ↦ (inv_pos.mpr (hp g hg)).le))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (mu_bound g)) 2) (hp g hg).le

theorem weighted_lift (hZ : Tilt Z) (hq : 0 < q) (hf : f ∣ q) (ψ : DC f)
    (β : ℕ → ℂ) (I : Finset ℕ) :
    ‖twistI β I (changeLevel hf ψ)‖^2 ≤
      localCost Z (q/f) * ∑ g ∈ (q/f).divisors with Squarefree g,
        Z g * ‖twistI (sieved β g) I ψ‖^2 := by
  have hp := Nat.div_pos (Nat.le_of_dvd hq hf) (Nat.pos_of_dvd_of_pos hf hq)
  rw [lift_part,sieve_identity hp]
  have he (g : ℕ) : ∑ n ∈ I with g ∣ n, β n * ψ n = twistI (sieved β g) I ψ := by
    simp only [twistI,sieved,ite_mul,zero_mul,sum_filter]
  simp_rw [he]
  exact weighted_mobius hZ hp _

def packetSq (β : ℕ → ℂ) (I : Finset ℕ) (f q : ℕ) :=
  ∑ χ : DC q with χ.conductor = f, ‖twistI β I χ‖^2

theorem packet_nn (β : ℕ → ℂ) (I : Finset ℕ) (f q : ℕ) :
    0 ≤ packetSq β I f q := sum_nonneg fun _ _ ↦ sq_nonneg _

theorem weighted_packet (hW : Weight W) (hZ : Tilt Z) (hq : 0 < q) (hf : f ∣ q)
    (β : ℕ → ℂ) (I : Finset ℕ) :
    W (q/f) * packetSq β I f q ≤ E W Z (q/f) *
      ∑ g ∈ (q/f).divisors with Squarefree g, Z g * primitiveSq (sieved β g) I f := by
  let : NeZero q := ⟨hq.ne'⟩
  have hp := Nat.div_pos (Nat.le_of_dvd hq hf) (Nat.pos_of_dvd_of_pos hf hq)
  rw [packetSq, sum_conductor hf,E,mul_assoc]
  refine mul_le_mul_of_nonneg_left
    ((sum_le_sum fun ψ _ ↦ weighted_lift hZ hq hf ψ β I).trans_eq ?_) (hW.nn hp)
  rw [← mul_sum,sum_comm]
  exact congrArg (_ * ·) (sum_congr rfl fun _ _ ↦ (mul_sum ..).symm)

end
end
end ConductorCutoffs.Sieve
