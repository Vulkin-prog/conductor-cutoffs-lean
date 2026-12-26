module

public import ConductorCutoffs.PrimitiveGrids

/-! # The two weights of the induced large sieve

The submultiplicative weight can be zero. In particular its extension
by zero from any divisor-closed support is admissible. Complete
multiplicativity is only imposed on positive arguments.
-/

namespace ConductorCutoffs.Sieve
open Finset FreeNumerator

@[expose] public section
noncomputable section

structure Weight (w : ℕ → ℝ) : Prop where
  nn : ∀ {a : ℕ}, 0 < a → 0 ≤ w a
  sub : ∀ {a b : ℕ}, 0 < a → 0 < b → w (a*b) ≤ w a * w b

structure Tilt (Z : ℕ → ℝ) : Prop where
  pos : ∀ {a : ℕ}, 0 < a → 0 < Z a
  mul : ∀ {a b : ℕ}, 0 < a → 0 < b → Z (a*b) = Z a * Z b

variable {W Z : ℕ → ℝ} {a b s : ℕ}

theorem restrict_weight (A : ℕ → Prop) [DecidablePred A]
    (hd : ∀ {q d : ℕ}, 0 < q → A q → d ∣ q → A d)
    (hw : ∀ {a}, 0 < a → A a → 0 ≤ W a)
    (hm : ∀ {a b : ℕ}, 0 < a → 0 < b → A (a*b) → W (a*b) ≤ W a * W b) :
    Weight (fun a ↦ if A a then W a else 0) := by
  have hn {a : ℕ} (ha : 0 < a) : 0 ≤ if A a then W a else 0 := by
    split
    · exact hw ha ‹A a›
    · exact le_rfl
  refine ⟨fun ha ↦ hn ha,fun {a b} ha hb ↦ ?_⟩
  by_cases h : A (a*b)
  · have h1 := hd (Nat.mul_pos ha hb) h (dvd_mul_right a b)
    have h2 := hd (Nat.mul_pos ha hb) h (dvd_mul_left b a)
    rw [ite_eq_left h,ite_eq_left h1,ite_eq_left h2]
    exact hm ha hb h
  · rw [ite_eq_right h]
    exact mul_nonneg (hn ha) (hn hb)

theorem Weight.mul {V : ℕ → ℝ} (h : Weight W) (g : Weight V) :
    Weight (fun n ↦ W n * V n) :=
  ⟨fun ha ↦ mul_nonneg (h.nn ha) (g.nn ha),fun ha hb ↦
    (mul_le_mul (h.sub ha hb) (g.sub ha hb) (g.nn (Nat.mul_pos ha hb))
      (mul_nonneg (h.nn ha) (h.nn hb))).trans_eq (mul_mul_mul_comm ..)⟩

theorem Tilt.one (h : Tilt Z) : Z 1 = 1 := by
  have e := h.mul Nat.one_pos Nat.one_pos
  rw [one_mul] at e
  exact mul_left_cancel₀ (h.pos Nat.one_pos).ne' (e.symm.trans (mul_one _).symm)

theorem Tilt.prod (h : Tilt Z) (t : Finset ℕ) (ht : ∀ p ∈ t, 0 < p) :
    Z (∏ p ∈ t, p) = ∏ p ∈ t, Z p := by
  induction t using Finset.induction_on with
  | empty => simp [h.one]
  | @insert a t ha ih =>
    have hp : ∀ p ∈ t, 0 < p := fun p hp ↦ ht p (mem_insert_of_mem hp)
    rw [prod_insert ha,prod_insert ha,h.mul (ht a (mem_insert_self ..)) (prod_pos hp),ih hp]

def localCost (Z : ℕ → ℝ) (s : ℕ) := ∏ p ∈ s.primeFactors, (1 + (Z p)⁻¹)

def E (W Z : ℕ → ℝ) (s : ℕ) := W s * localCost Z s

theorem localCost_eq (h : Tilt Z) (hs : 0 < s) :
    localCost Z s = ∑ g ∈ s.divisors with Squarefree g, (Z g)⁻¹ := by
  rw [localCost,prod_one_add,Nat.sum_divisors_filter_squarefree hs.ne',Nat.factors_eq]
  refine sum_congr rfl fun t ht ↦ ?_
  have hp : ∀ p ∈ t, 0 < p :=
    fun p hpt ↦ (Nat.prime_of_mem_primeFactors ((mem_powerset.mp ht) hpt)).pos
  rw [t.prod_val,Function.id_def,h.prod t hp,prod_inv_distrib]

theorem localCost_lower (h : Tilt Z) (s : ℕ) : 1 ≤ localCost Z s :=
  one_le_prod₀ (fun _ hp ↦ le_add_of_nonneg_right
    (inv_nonneg.mpr (h.pos (Nat.prime_of_mem_primeFactors hp).pos).le))

theorem localCost_weight (h : Tilt Z) : Weight (localCost Z) := by
  refine ⟨fun {_} _ ↦ zero_le_one.trans (localCost_lower h _),fun {a b} ha hb ↦ ?_⟩
  have hh : 1 ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors, (1+(Z p)⁻¹) :=
    one_le_prod₀ (fun _ hp ↦ le_add_of_nonneg_right
      (inv_nonneg.mpr (h.pos (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1).pos).le))
  apply (le_mul_of_one_le_right (zero_le_one.trans (localCost_lower h _)) hh).trans_eq
  rw [localCost,Nat.primeFactors_mul ha.ne' hb.ne',prod_union_inter]
  rfl

theorem E_weight (hW : Weight W) (hZ : Tilt Z) : Weight (E W Z) :=
  hW.mul (localCost_weight hZ)

def D₁ (X : ℝ) (W Z : ℕ → ℝ) := ∑ s ∈ upto (2*X), E W Z s / s

/-- The restriction to squarefree indices implements the factor μ². -/
def D₂At (W Z : ℕ → ℝ) (n : ℕ) :=
  ∑ g ∈ n.divisors with Squarefree g, Z g * E W Z g / g

def D₂ (N : ℝ) (W Z : ℕ → ℝ) :=
  (insert 0 (upto (2*N))).sup' (insert_nonempty ..) (D₂At W Z)

theorem D₁_nonneg (X : ℝ) (hW : Weight W) (hZ : Tilt Z) : 0 ≤ D₁ X W Z :=
  sum_nonneg fun _ hs ↦ div_nonneg ((E_weight hW hZ).nn (upto_pos hs)) (Nat.cast_nonneg _)

theorem D₂At_le {N : ℝ} (hn : s ∈ upto (2*N)) (W Z : ℕ → ℝ) :
    D₂At W Z s ≤ D₂ N W Z :=
  le_sup' (D₂At W Z) (mem_insert_of_mem hn)

theorem D₂_nonneg (N : ℝ) (W Z : ℕ → ℝ) : 0 ≤ D₂ N W Z := by
  have h := le_sup' (D₂At W Z) (mem_insert_self 0 (upto (2*N)))
  have e : D₂At W Z 0 = 0 := by simp [D₂At]
  rw [e] at h
  exact h

end
end
end ConductorCutoffs.Sieve
