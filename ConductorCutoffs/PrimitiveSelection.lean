module

public import ConductorCutoffs.BlockMean

/-! # Free choice of the interval family at each conductor -/

namespace ConductorCutoffs.Restricted
open Finset FreeNumerator FreeNumerator.Conduct Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open PrimeVariance
variable {X N R Q Z : ℝ} {β : ℕ → ℂ} {κ : Type*}
    {T : Finset κ} {I : ℕ → κ → Finset ℕ}

/-- The collection of all primitive characters, with no modulus index. -/
def primitivePool (R : ℝ) : Finset ((f : ℕ) × DC f) :=
  (box R).sigma primitive

theorem primitive_select (hr : 0 ≤ R) (hn : 1 ≤ N) (T : Finset κ) :
    Tree.SelectedBound N (primitivePool R) T (56*N+16*R^2)
      (fun x _ n ↦ x.2 n) := by
  intro _ _ β
  rw [primitivePool,sum_sigma]
  simpa only [one_mul,primitiveSq,twistI] using primitive_one hr (by linarith : 1 ≤ 2*N) β

theorem primitive_moving (p : Logs X Z) (hr : 0 ≤ R) (hn : 1 ≤ N) (hx : N ≤ X)
    (hi : Tree.Separate N (box R) T I) (β : ℕ → ℂ) :
    ∑ f ∈ box R, ∑ i ∈ T, primitiveSq β (I f i) f ≤
      Z^3 * (N+R^2) * l2 (box N) β^2 := by
  obtain ⟨j,hj,hz⟩ := tree_height hn hx
  have ha : Tree.Separate N (primitivePool R) T (fun x i ↦ I x.1 i) :=
    ⟨fun _ h ↦ hi.interval _ (mem_sigma.mp h).1,fun _ h ↦ hi.uniq _ (mem_sigma.mp h).1⟩
  have hnp : 0 ≤ N := by linarith
  have ht := Tree.disjoint_bound ha (primitive_select hr hn T) (by positivity) hnp hj β
  rw [primitivePool,sum_sigma] at ht
  refine le_trans (le_of_eq (Eq.symm ?_)) (ht.trans ?_)
  · exact sum_congr rfl fun _ _ ↦ sum_comm
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have he : (j:ℝ)+1 ≤ Z := by linarith [p.log]
  have hp := p.pos
  calc
    _ ≤ 2*Z^2 * (56*(N+R^2)) := by
      gcongr
      nlinarith [sq_nonneg R]
    _ = 112*Z^2 * (N+R^2) := by ring
    _ ≤ _ := by
      rw [pow_succ' Z 2]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((by norm_num : (112:ℝ) ≤ 2^20).trans p.big)
          (sq_nonneg _)) (by positivity)

def divNorm (N : ℝ) (β : ℕ → ℂ) :=
  ∑ n ∈ box N, divisorCount n * ‖β n‖^2

theorem sieve_price (X N : ℝ) (β : ℕ → ℂ) :
    ∑ g ∈ upto (2*X), l2 (box N) (sieved β g)^2 ≤ divNorm N β := by
  simp_rw [l2_sq]
  rw [sum_comm]
  refine sum_le_sum fun n hn ↦ ?_
  have he (g : ℕ) : ‖sieved β g n‖^2 = if g ∣ n then ‖β n‖^2 else 0 := by
    by_cases h : g ∣ n <;> simp [sieved,h]
  simp_rw [he]
  rw [← sum_filter,sum_const,nsmul_eq_mul,divisorCount]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (sq_nonneg _)
  exact fun _ h ↦ Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,(pos_box hn).ne'⟩

def powerAt (X : ℝ) (β : ℕ → ℂ) (T : Finset κ) (I : κ → Finset ℕ) (f : ℕ) :=
  ∑ i ∈ T, ∑ g ∈ upto (2*X), primitiveSq (sieved β g) (I i) f

theorem power_nn (X : ℝ) (β : ℕ → ℂ) (T : Finset κ) (I : κ → Finset ℕ) (f : ℕ) :
    0 ≤ powerAt X β T I f := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ prim_nn ..

theorem power_bound (p : Logs X Z) (hr : 0 ≤ R) (hn : 1 ≤ N) (hx : N ≤ X)
    (hi : Tree.Separate N (box R) T I) (β : ℕ → ℂ) :
    ∑ f ∈ box R, powerAt X β T (I f) f ≤ Z^3 * (N+R^2) * divNorm N β := by
  have hp := p.pos
  have hnp : 0 ≤ N := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sieve_price X N β) (by positivity : 0 ≤ Z^3*(N+R^2)))
  rw [mul_sum]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun g _ ↦ primitive_moving p hr hn hx hi (sieved β g))
  rw [sum_comm (s := upto (2*X))]
  exact sum_congr rfl fun f _ ↦ sum_comm

end
end
end ConductorCutoffs.Restricted
