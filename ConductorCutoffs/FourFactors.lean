module

public import ConductorCutoffs.DivisorWeights
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-! # An ordered quadruple of first factors

Multiplying four bounds on the number of admissible multiples avoids
choosing the smallest coordinate. The lcm controls the remaining loss.
-/

namespace ConductorCutoffs
open Real Finset

@[expose] public section
noncomputable section

abbrev Quad := Fin 4 → ℕ

/-- Admissible quadruples in the symmetric truncation. -/
def tuples (K : ℝ) (A : ℕ) : Finset Quad :=
  Fintype.piFinset (fun _ ↦ (factors K A).image Prod.fst)

def modulus (d : Quad) := univ.lcm d
def volume (d : Quad) := ∏ i, d i

variable {K : ℝ} {d : Quad} {A : ℕ}

theorem expand_four (K : ℝ) (A : ℕ) :
    shortWeight K A ^ 4 = ∑ d ∈ tuples K A, (√(volume d : ℝ))⁻¹ := by
  let S := (factors K A).image Prod.fst
  have he : shortWeight K A = ∑ b ∈ S, (√(b : ℝ))⁻¹ := by
    unfold shortWeight S
    rw [sum_image (factors_fst_inj K A)]
  have hh := prod_univ_sum (fun _ : Fin 4 ↦ S) (fun _ b ↦ (√(b : ℝ))⁻¹)
  rw [prod_const, card_univ, Fintype.card_fin] at hh
  rw [he, hh]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [volume, Nat.cast_prod, sqrt_prod _ (by intros; positivity), prod_inv_distrib]

theorem tuples_coord (h : d ∈ tuples K A) (i : Fin 4) :
    d i ∈ A.divisors ∧ (A : ℝ) ≤ K * d i := by
  obtain ⟨p,hp,he⟩ := mem_image.mp (Fintype.mem_piFinset.mp h i)
  rw [← he]
  exact ⟨factors_fst_mem hp, factors_cap hp⟩

theorem tuples_positive (h : d ∈ tuples K A) : ∀ i, 0 < d i :=
  fun i ↦ Nat.pos_of_mem_divisors (tuples_coord h i).1

theorem tuples_dvd (h : d ∈ tuples K A) : modulus d ∣ A :=
  lcm_dvd fun i _ ↦ (Nat.mem_divisors.mp (tuples_coord h i).1).1

theorem tuples_index_pos (h : d ∈ tuples K A) : 0 < A :=
  Nat.pos_of_ne_zero (Nat.mem_divisors.mp (tuples_coord h 0).1).2

theorem modulus_pos (h : ∀ i, 0 < d i) : 0 < modulus d :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i _ ↦ (h i).ne')

theorem volume_pos (h : ∀ i, 0 < d i) : 0 < volume d :=
  prod_pos fun i _ ↦ h i

theorem modulus_le (h : ∀ i, 0 < d i) : modulus d ≤ volume d :=
  Nat.le_of_dvd (volume_pos h) (lcm_dvd fun _ hi ↦ dvd_prod_of_mem d hi)

/-- There are at most `τ(n)^4` quadruples of given lcm `n > 0`. -/
theorem modulus_fiber (S : Finset Quad) {n : ℕ} (hn : 0 < n) :
    ((S.filter (fun d ↦ modulus d = n)).card : ℝ) ≤ divisorCount n ^ 4 := by
  let U := Fintype.piFinset (fun _ : Fin 4 ↦ n.divisors)
  have he : S.filter (fun d ↦ modulus d = n) ⊆ U := by
    intro x hx
    refine Fintype.mem_piFinset.mpr fun i ↦ Nat.mem_divisors.mpr ⟨?_,hn.ne'⟩
    rw [← (mem_filter.mp hx).2]
    exact dvd_lcm (mem_univ i)
  have hu : U.card = n.divisors.card ^ 4 := by
    simp [U, Fintype.card_piFinset]
  rw [divisorCount, ← Nat.cast_pow, ← hu]
  exact Nat.cast_le.mpr (card_le_card he)

/-- Count multiples of a fixed lcm by dividing through by the lcm. -/
theorem tuple_occurrences (hk : 0 ≤ K) (T : Finset ℕ) (h : ∀ i, 0 < d i) (i : Fin 4) :
    ((T.filter fun A ↦ d ∈ tuples K A).card : ℝ) * modulus d ≤ K * d i := by
  have hn := modulus_pos h
  have hr : 0 ≤ K * (d i : ℝ) / modulus d := by positivity
  rw [← le_div_iff₀ (by positivity)]
  refine le_trans ?_ (positiveBox_card hr)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun A ↦ A / modulus d)
  · intro A hA
    have hu := (mem_filter.mp hA).2
    have ha := tuples_index_pos hu
    have hd := tuples_dvd hu
    refine (mem_positiveBox _ hr).mpr ⟨Nat.div_pos (Nat.le_of_dvd ha hd) hn,?_⟩
    rw [le_div_iff₀ (by positivity), ← Nat.cast_mul, Nat.div_mul_cancel hd]
    exact (tuples_coord hu i).2
  · intro A hA B hB he
    have hh := congrArg (fun m ↦ m * modulus d) he
    simpa only [Nat.div_mul_cancel (tuples_dvd (mem_filter.mp hA).2),
      Nat.div_mul_cancel (tuples_dvd (mem_filter.mp hB).2)] using hh

end
end
end ConductorCutoffs
