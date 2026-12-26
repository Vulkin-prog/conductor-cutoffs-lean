module

public import ConductorCutoffs.RestrictedAtoms

/-! # One character conductor at one additive denominator -/

namespace ConductorCutoffs.Restricted
open Finset FreeNumerator FreeNumerator.Conduct Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open PrimeVariance Proj

variable {X Z M R Y : ℝ} {q f d k : ℕ} {α : ℕ → ℂ}
    {κ : Type*} {T : Finset κ} {I J : κ → Finset ℕ}

def test (q c : ℕ) (F D : ℝ) (f d : ℕ) (β : ℕ → ℂ) (I : Finset ℕ) (k : ℕ) :=
  project (univ.filter fun χ : DC q ↦ χ.conductor = f) (symbol q c F D d β I) k

def chunk (q c : ℕ) (F D : ℝ) (f d : ℕ) (α β : ℕ → ℂ) (T : Finset κ)
    (I J : κ → Finset ℕ) :=
  ∑ i ∈ T, rectangle β (I i) (J i) (fun m n ↦ α m * atom q c F D f d m n)

theorem test_eq (hk : denom q k = d) (c : ℕ) (F D : ℝ) (f : ℕ) (β : ℕ → ℂ)
    (I : Finset ℕ) :
    test q c F D f d β I k =
      ∑ n ∈ I, β n * ∑ χ : DC q with χ.conductor = f, coeff q c F D n k χ := by
  simp only [test,project,symbol,twistI,coeff,zeta,mul_sum,sum_mul,hk]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem chunk_eq (q c : ℕ) (F D : ℝ) (f d : ℕ) (α β : ℕ → ℂ) (T : Finset κ)
    (I J : κ → Finset ℕ) :
    chunk q c F D f d α β T I J =
      ∑ k ∈ range q with denom q k = d, ∑ i ∈ T,
        U q α (J i) k * test q c F D f d β (I i) k := by
  rw [sum_comm (s := (range q).filter _)]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [rectangle,atom,mul_sum]
  have flip (S : Finset ℕ) (g : ℕ → ℕ → ℂ) :
      ∑ j ∈ S, ∑ k ∈ range q with denom q k = d, g j k =
        ∑ k ∈ range q with denom q k = d, ∑ j ∈ S, g j k := sum_comm
  simp_rw [flip (J i),flip (I i)]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [U_eq,test_eq (mem_filter.mp hk).2,mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun _ _ ↦ ?_
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem test_bound [NeZero q] (p : Logs X Z) (hr : 0 ≤ R) (hy : 0 < Y)
    (hf : f ∈ box R) (hd : d ∈ q.divisors) (hd' : d ∈ box Y) (hx : (q:ℝ) ≤ 2*X)
    (c : ℕ) (F D : ℝ) (β : ℕ → ℂ) (I : Finset ℕ) :
    ∑ k ∈ range q with denom q k = d, ‖test q c F D f d β I k‖^2 ≤
      2*Z^2*(R/Y) * packetSq β I f q := by
  refine (transfer_sq (F := 2*R) hd _ _ ?_).trans ?_
  · intro χ hχ
    rw [(mem_filter.mp hχ).2]
    exact le_box hr hf
  exact mul_le_mul (price_phi p hr hy hd' ((Nat.cast_le.mpr (Nat.divisor_le hd)).trans hx))
    (sum_le_sum fun _ _ ↦ pow_le_pow_left₀ (norm_nonneg _) (symbol_le ..) 2)
    (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)

theorem chunk_bound [NeZero q] (p : Logs X Z) (h : Grids.Chunks M α T J)
    (hr : 0 ≤ R) (hy : 0 < Y) (hf : f ∈ box R) (hd : d ∈ q.divisors) (hd' : d ∈ box Y)
    (hx : (q:ℝ) ≤ 2*X) (c : ℕ) (F D : ℝ) (β : ℕ → ℂ) (I : κ → Finset ℕ) :
    ‖chunk q c F D f d α β T I J‖^2 ≤ cost Z M R Y 1 * Proj.packet q β T I f := by
  have ht := cauchy (((range q).filter fun k ↦ denom q k = d) ×ˢ T)
    (fun _ ↦ 1) (fun x ↦ U q α (J x.2) x.1) (fun x ↦ test q c F D f d β (I x.2) x.1)
    (fun _ _ ↦ one_pos)
  simp only [sum_product,inv_one,one_mul,first_at hd] at ht
  have hm := zero_le_one.trans h.size
  have hp := Nat.pos_of_mem_divisors hd
  have hu : Grids.block α T J d ≤ (56*M+8*Y)*M :=
    (single_le_sum (fun n _ ↦ Grids.block_nn α T J n) (Nat.mem_divisors_self d hp.ne')).trans
      ((Grids.grid h hp).trans (mul_le_mul_of_nonneg_right (by linarith [le_box hy.le hd']) hm))
  rw [chunk_eq]
  refine ht.trans ?_
  have he : ∑ k ∈ range q with denom q k = d, ∑ i ∈ T,
      ‖test q c F D f d β (I i) k‖^2 ≤ 2*Z^2*(R/Y) * Proj.packet q β T I f := by
    rw [sum_comm,Proj.packet,mul_sum]
    exact sum_le_sum fun i _ ↦ test_bound p hr hy hf hd hd' hx c F D β (I i)
  refine (mul_le_mul hu he (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
    (by have := hy.le; positivity)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (packet_nonneg ..)
  simpa only [mul_one] using cost_mul p hm hr hy.le (by norm_num : (0:ℝ) ≤ 1)

end
end
end ConductorCutoffs.Restricted
