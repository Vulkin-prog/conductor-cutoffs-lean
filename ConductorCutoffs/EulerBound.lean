module

public import ConductorCutoffs.EulerExtension

/-! # Finite Euler majorants for arbitrary nonnegative submultiplicative weights -/

namespace ConductorCutoffs.Euler
open Finset Filter Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {f c : ℕ → ℝ} {S T : Finset ℕ} {n : ℕ}

theorem prime_majorant (hf : Weight f) (h1 : f 1 ≤ 1) (n : ℕ)
    (h : ∀ p ∈ n.primeFactors, ∀ k : ℕ, 0 < k → (∑ e ∈ range (k+1), f (p^e)) ≤ exp (c p)) :
    divisors f n ≤ exp (∑ p ∈ n.primeFactors, c p) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [divisors]
  | one => simpa [divisors] using h1
  | prime_pow p k hp hk =>
    rw [Nat.primeFactors_prime_pow hk.ne' hp] at h ⊢
    rw [divisors_local hp,sum_singleton]
    exact h p (mem_singleton_self _) _ hk
  | coprime a b ha hb hab ia ib =>
    have hpa : 0 < a := by omega
    have hpb : 0 < b := by omega
    rw [hab.primeFactors_mul] at h ⊢
    rw [sum_union ((Nat.disjoint_primeFactors hpa.ne' hpb.ne').mpr hab),exp_add]
    refine ((divisors_weight hf).sub hpa hpb).trans ?_
    exact mul_le_mul (ia (fun _ hp ↦ h _ (mem_union_left _ hp)))
      (ib (fun _ hp ↦ h _ (mem_union_right _ hp)))
      ((divisors_weight hf).nn hpb) (exp_pos _).le

theorem finite_majorant (hf : Weight f) (h1 : f 1 ≤ 1) (hc : ∀ p ∈ T, 0 ≤ c p)
    (hs : ∀ n ∈ S, 0 < n ∧ n.primeFactors ⊆ T)
    (h : ∀ p ∈ T, p.Prime → ∀ k : ℕ, 0 < k → (∑ e ∈ range (k+1), f (p^e)) ≤ exp (c p)) :
    ∑ n ∈ S, f n ≤ exp (∑ p ∈ T, c p) := by
  let L := ∏ n ∈ S, n
  have hp : 0 < L := prod_pos fun n hn ↦ (hs n hn).1
  have ht : L.primeFactors ⊆ T := by
    intro p hL
    obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hL
    obtain ⟨n,hn,hd⟩ := (hpr.prime.dvd_finsetProd_iff (fun a : ℕ ↦ a)).mp hpd
    exact (hs n hn).2 (Nat.mem_primeFactors.mpr ⟨hpr,hd,(hs n hn).1.ne'⟩)
  have hu : S ⊆ L.divisors := fun n hn ↦
    Nat.mem_divisors.mpr ⟨dvd_prod_of_mem (fun a : ℕ ↦ a) hn,hp.ne'⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg hu (fun _ hd _ ↦
    hf.nn (Nat.pos_of_mem_divisors hd))) ?_
  exact (prime_majorant hf h1 L (c := c) fun p hL ↦ h p (ht hL)
      (Nat.prime_of_mem_primeFactors hL)).trans
    (exp_le_exp.mpr (sum_le_sum_of_subset_of_nonneg ht (fun p hp _ ↦ hc p hp)))

theorem weight_prod (hf : Weight f) (h1 : f 1 ≤ 1) (S : Finset ℕ) (g : ℕ → ℕ)
    (hg : ∀ n ∈ S, 0 < g n) : f (∏ n ∈ S, g n) ≤ ∏ n ∈ S, f (g n) := by
  induction S using Finset.induction_on with
  | empty => simpa using h1
  | @insert a S ha ih =>
    have hp := hg a (mem_insert_self ..)
    have hq : ∀ n ∈ S, 0 < g n := fun n hn ↦ hg _ (mem_insert_of_mem hn)
    rw [prod_insert ha,prod_insert ha]
    exact (hf.sub hp (prod_pos hq)).trans (mul_le_mul_of_nonneg_left (ih hq) (hf.nn hp))

theorem squarefree_sum (hf : Weight f) (h1 : f 1 ≤ 1) (hn : 0 < n) :
    ∑ d ∈ n.divisors with Squarefree d, f d ≤ exp (∑ p ∈ n.primeFactors, f p) := by
  have hh : ∏ p ∈ n.primeFactors, (1+f p) ≤ exp (∑ p ∈ n.primeFactors, f p) := by
    rw [exp_sum]
    exact Finset.prod_le_prod₀ (fun p hp ↦ add_nonneg zero_le_one
      (hf.nn (Nat.prime_of_mem_primeFactors hp).pos)) fun p _ ↦
      by simpa only [add_comm] using add_one_le_exp (f p)
  refine le_trans ?_ hh
  rw [prod_one_add,Nat.sum_divisors_filter_squarefree hn.ne',Nat.factors_eq]
  refine sum_le_sum fun t ht ↦ ?_
  rw [t.prod_val]
  exact weight_prod hf h1 t id fun _ hp ↦
    (Nat.prime_of_mem_primeFactors ((mem_powerset.mp ht) hp)).pos

end
end
end ConductorCutoffs.Euler
