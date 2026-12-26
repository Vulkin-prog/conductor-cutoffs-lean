module

public import ConductorCutoffs.BoxAverage

/-! # The close and distant pairs in the quadratic estimate -/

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

def W (a : ℤ) (s : Finset ℕ) (γ : ℕ → ℝ) (n : ℕ) :=
  ∑ d ∈ s, γ d * U a d n

def debt (a : ℤ) (s : Finset ℕ) (γ : ℕ → ℝ) (M y σ : ℝ) (n : ℕ) :=
  ∑ d ∈ s, ∑ e ∈ s with far y σ d e, γ d*γ e*av M (fun m ↦ |pairAt a d e n m|)

def cost (M y θ σ : ℝ) := 2*exp ((θ+σ)*y)/M

theorem W_square (a : ℤ) (s : Finset ℕ) (γ : ℕ → ℝ) (m n : ℕ) :
    W a s γ (m*n)^2 =
      ∑ d ∈ s, ∑ e ∈ s, γ d*γ e*pairAt a d e n m := by
  rw [W,sq,sum_mul]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun e _ ↦ by rw [pairAt,mul_comm n m];ring

theorem close_period (hd : 0 < d) (hu : (d:ℝ) ≤ exp (θ*y)) (hf : ¬ far y σ d e) :
    ((d.lcm e : ℕ):ℝ) ≤ exp ((θ+σ)*y) := by
  have he : d.lcm e = d * gap d e := by
    rw [lcm_gaps _ _ (Nat.gcd_pos_of_pos_left _ hd),← mul_assoc,Nat.gcd_comm d e,gap_mul]
  rw [he,Nat.cast_mul,add_mul,exp_add]
  exact mul_le_mul hu (le_of_not_gt hf) (by positivity) (exp_pos _).le

theorem Good.near_bound (hd : Good a d) (he : Good a e)
    (hu : (d:ℝ) ≤ exp (θ*y)) (hf : ¬ far y σ d e) (hM : 0 < M) (n : ℕ) :
    av M (pairAt a d e n) ≤
      (if d = e then 1 else 0) + cost M y θ σ * (2^Resonator.delta d e * gcdKernel d e) := by
  obtain ⟨hl,hh⟩ := hd.fixed he n
  refine ((pair_cycle a d e n).av_le (Nat.lcm_pos hd.pos he.pos) hM).trans (add_le_add ?_ ?_)
  · rw [hl]
    have h₀ : (d.totient:ℝ)/d ≤ 1 :=
      (div_le_one (by exact_mod_cast hd.pos : (0:ℝ) < d)).mpr (by exact_mod_cast Nat.totient_le _)
    split_ifs <;> first | assumption | tauto | norm_num
  exact mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (close_period hd.pos hu hf) two_pos.le) hM.le)
    hh (avg_nonneg _ fun _ ↦ abs_nonneg _) (by unfold cost; positivity)

theorem Good.all_pairs (hd : Good a d) (he : Good a e) (hd' : (d:ℝ) ≤ V)
    (he' : (e:ℝ) ≤ V) (hn : 0 < N) (hv : V^2 ≤ N) (m : ℕ) :
    av N (fun n ↦ |pairAt a d e n m|) ≤ 3 * (2^Resonator.delta d e * gcdKernel d e) := by
  have hl : ((d.lcm e : ℕ):ℝ) ≤ N := by
    refine le_trans (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.mul_pos hd.pos he.pos)
      (Nat.lcm_dvd_mul d e))) ?_
    rw [Nat.cast_mul]
    exact (mul_le_mul hd' he' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hd')).trans
      ((sq V).symm.trans_le hv)
  have heq : (fun n ↦ |pairAt a d e n m|) = fun n ↦ |pairAt a d e m n| := by
    funext n
    rw [pairAt,pairAt,mul_comm m n]
  rw [heq]
  exact ((pair_cycle a d e m).av_abs (Nat.lcm_pos hd.pos he.pos) hn hl).trans
    (mul_le_mul_of_nonneg_left (hd.fixed he m).2 (by norm_num))

end
end
end ConductorCutoffs.Signs
