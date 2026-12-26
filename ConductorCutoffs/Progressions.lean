module

public import ConductorCutoffs.PrimeClasses

/-! # Prime classes in arithmetic progressions -/

namespace ConductorCutoffs.Primes
open Finset Real Filter
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

/-- The counting hypothesis holds for any reduced residue class. -/
theorem progression_density {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    Density {p : ℕ | p.Prime ∧ p ≡ a [MOD q]} (q.totient : ℝ)⁻¹ := by
  refine (Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha).congr fun x ↦ ?_
  have eq : initial {p : ℕ | p.Prime ∧ p ≡ a [MOD q]} x =
      (Ioc 0 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD q]) := by
    ext p
    simp only [initial, mem_filter, mem_Icc, mem_Ioc, Set.mem_ofPred, Nat.zero_le, true_and]
    exact ⟨fun h ↦ ⟨⟨h.2.1.pos,h.1⟩,h.2⟩, fun h ↦ ⟨h.1.2,h.2⟩⟩
  rw [ratio,count,eq]

/-- Distinct reduced residue classes, with no counting hypothesis. -/
def progressions {ι : Type*} (q : ℕ) [NeZero q] (a : ι → ℕ)
    (units : ∀ i, (a i).Coprime q)
    (distinct : Pairwise fun i j ↦ ¬ a i ≡ a j [MOD q]) : Classes ι where
  primes i := {p : ℕ | p.Prime ∧ p ≡ a i [MOD q]}
  b _ := (q.totient : ℝ)⁻¹
  pos _ := inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))
  prime _ _ h := h.1
  disjoint _ _ hij := Set.disjoint_left.mpr fun _ hp hq ↦
    distinct hij (hp.2.symm.trans hq.2)
  density i := progression_density (units i)

def oneFour : Classes Unit :=
  progressions 4 (fun _ ↦ 1) (by decide)
    (fun _ _ h ↦ False.elim (h (Subsingleton.elim ..)))

theorem half_one : ∑ i, oneFour.b i = 1/2 := by
  simp [oneFour,progressions,show Nat.totient 4 = 2 from by decide,one_div]

def oddFour : Classes Bool :=
  progressions 4 (fun i ↦ if i then 1 else 3) (by decide) (by
    intro i j h
    cases i <;> cases j <;> first | contradiction | decide)

/-- Adjoining a single exceptional prime does not affect the asymptotic. -/
theorem Density.insert {P : Set ℕ} {b : ℝ} (hd : Density P b) (p : ℕ) :
    Density (Insert.insert p P) b := by
  by_cases hp : p ∈ P
  · simpa only [Set.insert_eq_of_mem hp] using hd
  have hh : Tendsto (fun x ↦ ratio P x + log x / x) atTop (nhds b) := by
    simpa using (show Tendsto (ratio P) atTop (nhds b) from hd).add
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (p : ℝ)] with x hx
  have hpx : p ≤ ⌊x⌋₊ := Nat.le_floor hx
  have he : initial (Insert.insert p P) x = Insert.insert p (initial P x) := by
    ext n
    by_cases hn : n = p
    · simp [hn,initial,hpx]
    · simp [initial,hn]
  have hn : p ∉ initial P x := by simp [initial,hp]
  rw [ratio,ratio,count,count,he,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
  rw [add_mul,one_mul,add_div]

def splitFour (includeTwo : Bool) : Classes Bool where
  primes i := if includeTwo ∧ i then insert 2 (oddFour.primes i) else oddFour.primes i
  b _ := 1/2
  pos _ := by norm_num
  prime i p hp := by
    split at hp
    · rcases hp with rfl|h
      · decide
      · exact oddFour.prime i _ h
    · exact oddFour.prime i _ hp
  disjoint := by
    intro i j h
    have hu : ∀ k, 2 ∉ oddFour.primes k := by
      intro k he
      have hh : 2 ≡ (if k then 1 else 3) [MOD 4] := he.2
      cases k <;> revert hh <;> decide
    refine Set.disjoint_left.mpr fun p hp hq ↦ ?_
    have he : p ∈ oddFour.primes i → p ∈ oddFour.primes j → False :=
      fun e ↦ Set.disjoint_left.mp (oddFour.disjoint h) e
    split at hp <;> split at hq
    · simp_all
    · rcases hp with rfl|h'
      · exact hu j hq
      · exact he h' hq
    · rcases hq with rfl|h'
      · exact hu i hp
      · exact he hp h'
    · exact he hp hq
  density i := by
    have hh : Density (oddFour.primes i) (1/2) := by
      have eq : oddFour.b i = 1/2 := by
        simp [oddFour,progressions,show Nat.totient 4 = 2 from by decide,one_div]
      rw [← eq]
      exact oddFour.density i
    split
    · exact hh.insert 2
    · exact hh

end
end
end ConductorCutoffs.Primes
