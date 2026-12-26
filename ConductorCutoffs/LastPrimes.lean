module

public import ConductorCutoffs.PrimitivePointwise
public import ConductorCutoffs.PrimeReservoir
public import ConductorCutoffs.GramDilation

/-! # Last prime and prime support of the two sequences -/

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
variable {L T : Finset ℕ} {u v w δ ε ρ κ : ℝ} {a₀ : ℕ}

/-- The full set of possible last primes, with both endpoints included. -/
def last (P : Classes ι) (V D : ℝ) :=
  (upto (7/10*(V/D))).filter fun l ↦ l.Prime ∧ P.admissible l ∧ 3/5*(V/D) ≤ l

def firstSet (M : ℝ) := (box M).filter Nat.Prime

theorem mem_last (hV : 0 < V) (hD : 0 < D) : l ∈ last P V D ↔
    l.Prime ∧ P.admissible l ∧ 3/5*(V/D) ≤ l ∧ (l:ℝ) ≤ 7/10*(V/D) := by
  simp only [last,upto,mem_filter,mem_Ioc,Nat.le_floor_iff (by positivity : 0 ≤ 7/10*(V/D))]
  exact ⟨fun h ↦ ⟨h.2.1,h.2.2.1,h.2.2.2,h.1.2⟩,
    fun h ↦ ⟨⟨h.1.pos,h.2.2.2⟩,h.1,h.2.1,h.2.2.1⟩⟩

theorem last_card [Nonempty ι] (P : Classes ι) (hθ : θ < 1) (B : ℝ) :
    ∃ κ, 0 < κ ∧ ∀ᶠ y : ℝ in atTop, ∀ {D : ℝ}, 1 ≤ D → D ≤ exp (θ*y) →
      y^B < 3/5*(exp y / D) ∧ κ*((exp y / D)/y) ≤ (last P (exp y) D).card := by
  let j : ι := Classical.arbitrary _
  obtain ⟨κ,hk,hh⟩ := (P.density j).many (P.pos j) (by norm_num : (0:ℝ)<3/5)
    (by norm_num : (3/5:ℝ)<7/10) (sub_pos.mpr hθ) one_pos one_pos B
  refine ⟨κ,hk,?_⟩
  filter_upwards [hh] with y H D hD ht
  have hd := zero_lt_one.trans_le hD
  have h₀ := scale_lower hd ht one_pos le_rfl
  have h₁ := scale_upper (y := y) hD le_rfl
  rw [div_one,div_one] at h₀
  rw [div_one] at h₁
  obtain ⟨h₂,h₃⟩ := H _ (by simpa using h₀) h₁
  refine ⟨h₂,(le_add_of_nonneg_left zero_le_one).trans (h₃.trans (Nat.cast_le.mpr
    (card_le_card fun l hl ↦ ?_)))⟩
  obtain ⟨h₄,h₅,h₆⟩ := (mem_between (by positivity) (by positivity)).mp hl
  have hp := P.prime j l h₆
  exact (mem_last (exp_pos y) hd).mpr ⟨hp,(P.prime_iff hp).mpr ⟨j,h₆⟩,h₄.le,h₅⟩

theorem first_card (hM : 0 ≤ M) : ((firstSet M).card:ℝ) ≤ 2*M :=
  (Nat.cast_le.mpr (card_filter_le ..)).trans (card_box hM)

theorem first_mem (hm : m ∈ firstSet M) : m ∈ box M ∧ m.Prime := mem_filter.mp hm

end
end
end ConductorCutoffs.Signs
