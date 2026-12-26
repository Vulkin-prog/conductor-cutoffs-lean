module

public import ConductorCutoffs.PrimeSupply
public import ConductorCutoffs.ResonatorSelection

/-! # Admissible integers and optional squarefreeness and Möbius sign -/

namespace ConductorCutoffs.Primes
open MeasureTheory Real Filter Finset
open scoped ENNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open ArithmeticFunction Resonator Profiles
variable {ι : Type*} {P : Classes ι} {b x y z u' v t A B C D θ σ δ η ε : ℝ} {m n p q : ℕ}

theorem Classes.admissible.mul (hm : P.admissible m) (hn : P.admissible n)
    (hm' : 0 < m) (hn' : 0 < n) : P.admissible (m*n) := by
  intro p hp
  rw [Nat.primeFactors_mul hm'.ne' hn'.ne',mem_union] at hp
  exact hp.elim (hm p) (hn p)

theorem Classes.large [Nonempty ι] (P : Classes ι) (T : ℝ) :
    ∃ p : ℕ, Nat.Prime p ∧ P.admissible p ∧ T < p := by
  let j : ι := Classical.arbitrary _
  obtain ⟨x,hx,p,hp,hx',_⟩ := ((eventually_gt_atTop T).and
    ((P.density j).exists_prime (P.pos j) zero_lt_one (by norm_num : (1:ℝ) < 2))).exists
  have hh := P.prime j p hp
  exact ⟨p,hh,(P.prime_iff hh).mpr ⟨j,hp⟩,hx.trans (by simpa using hx')⟩

/-- An allowed restriction contains at least one of the two squarefree
Möbius classes. -/
def SignChoice (A : ℕ → Prop) :=
  ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ n : ℕ, Squarefree n → moebius n = e → A n

theorem SignChoice.trivial : SignChoice (fun _ ↦ True) :=
  ⟨1,Or.inl rfl,fun _ _ _ ↦ True.intro⟩

theorem SignChoice.squarefree : SignChoice Squarefree :=
  ⟨1,Or.inl rfl,fun _ h _ ↦ h⟩

theorem SignChoice.fixed {e : ℤ} (he : e = 1 ∨ e = -1) :
    SignChoice (fun n ↦ Squarefree n ∧ moebius n = e) :=
  ⟨e,he,fun _ h h' ↦ ⟨h,h'⟩⟩

theorem parity_mu (hn : Squarefree n) : moebius n = (-1:ℤ)^(omega n % 2) := by
  have hh := (cardDistinctFactors_eq_cardFactors_iff_squarefree hn.ne_zero).mpr hn
  rw [moebius_apply_of_squarefree hn,← hh,cardDistinctFactors_eq_card_primeFactors,
    ← show omega n = n.primeFactors.card from rfl]
  conv_lhs => rw [← Nat.mod_add_div (omega n) 2,pow_add,pow_mul,neg_one_sq,one_pow,mul_one]

theorem switch {e z : ℤ} (he : e = 1 ∨ e = -1) (hz : |z| = 1) (hp : p.Prime) :
    ∃ k : ℕ, (k = 1 ∨ k = p) ∧ z * (moebius k * (-1)) = e := by
  by_cases hh : z = e
  · exact ⟨p,Or.inr rfl,by rw [moebius_apply_prime hp,hh];ring⟩
  refine ⟨1,Or.inl rfl,?_⟩
  rw [moebius_apply_one]
  rw [abs_eq (by norm_num : (0:ℤ) ≤ 1)] at hz
  omega

theorem small_switch (hp : p.Prime) (ha : P.admissible p) (hk : n = 1 ∨ n = p) :
    0 < n ∧ n ≤ p ∧ Squarefree n ∧ P.admissible n := by
  rcases hk with rfl|rfl
  · exact ⟨Nat.one_pos,hp.one_le,squarefree_one,P.one⟩
  exact ⟨hp.pos,le_rfl,hp.squarefree,ha⟩

theorem small_coprime (hn : 0 < n) (hu : (n:ℝ) ≤ y)
    (hm : ∀ p ∈ m.primeFactors, y < p) (hm' : 0 < m) : m.Coprime n := by
  refine Nat.coprime_of_dvd fun p hp hd hd' ↦ ?_
  have h₀ := hm p (Nat.mem_primeFactors.mpr ⟨hp,hd,hm'.ne'⟩)
  exact h₀.not_ge ((show (p:ℝ) ≤ n by exact_mod_cast Nat.le_of_dvd hn hd').trans hu)

theorem large_coprime (hp : p.Prime) (hu : y < p)
    (hm : ∀ q ∈ m.primeFactors, (q:ℝ) ≤ y) (hm' : 0 < m) : m.Coprime p := by
  exact (hp.coprime_iff_not_dvd.mpr fun hd ↦ hu.not_ge
    (hm p (Nat.mem_primeFactors.mpr ⟨hp,hd,hm'.ne'⟩))).symm

end
end
end ConductorCutoffs.Primes
