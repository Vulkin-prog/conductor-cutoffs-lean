module

public import ConductorCutoffs.SignExtension

/-! # Uniform supply of completing primes for all the close pairs -/

namespace ConductorCutoffs.Signs
open Real Finset Filter ArithmeticFunction PrimeVariance
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {d e f g j k l m n p q r x z : ℕ} {a : ℤ} {X Y M N V Q D : ℝ}
open FreeNumerator Resonator Primes
variable {F G : ℕ → ℝ} {y B θ σ η K c A r' : ℝ} {s : Finset ℕ} {γ : ℕ → ℝ}
variable {ι : Type*} {P : Classes ι}
variable {L T : Finset ℕ} {u v w δ ε ρ κ : ℝ} {a₀ : ℕ}
variable {b : System y} {ξ : ℝ}
open Profiles hiding gap
open Cells
variable {O : Set (Profile ι)} {J : ℕ → Prop} {i t u₁ w₁ : ℕ} {C : ℝ}
variable {ρ₀ : ℝ}

def Supply (P : Classes ι) (y B δ σ C ρ₀ : ℝ) :=
  ∀ X : ℝ, exp ((δ-σ)*y)/C ≤ X → X ≤ exp (4*y) →
    ∀ l : ℕ, ∃ E : Finset ℕ, ρ₀*(X/y) ≤ E.card ∧
      ∀ p ∈ E, p.Prime ∧ P.admissible p ∧ y^B < p ∧ p ≠ l ∧ X < p ∧ (p:ℝ) ≤ 2*X

theorem supply [Nonempty ι] (P : Classes ι) (B : ℝ) (hd : σ < δ) (hc : 0 < C) :
    ∃ ρ₀, 0 < ρ₀ ∧ ∀ᶠ y : ℝ in atTop, Supply P y B δ σ C ρ₀ := by
  let i := Classical.arbitrary ι
  obtain ⟨ρ₀,hp,hh⟩ := (P.density i).abundant (P.pos i) one_pos (by norm_num : (1:ℝ) < 2)
    (sub_pos.mpr hd) hc (by norm_num : (0:ℝ)<4) B
  refine ⟨ρ₀,hp,?_⟩
  filter_upwards [hh] with y H X hl hu l
  obtain ⟨h₁,h₂⟩ := H X hl hu l
  have hx := (div_pos (exp_pos _) hc).trans_le hl
  refine ⟨_,h₂,?_⟩
  intro p h
  obtain ⟨hn,ht⟩ := mem_erase.mp h
  obtain ⟨h₃,h₄,h₅⟩ := (mem_between (by positivity) (by positivity)).mp ht
  have hpr := P.prime i p h₅
  exact ⟨hpr,(P.prime_iff hpr).mpr ⟨i,h₅⟩,h₁.trans h₃,hn,by simpa using h₃,h₄⟩

theorem supply_interval (hn : 0 < n) (hu : (n:ℝ) ≤ exp ((1+σ)*y)) (ht : 0 < t)
    (ht' : (t:ℝ) ≤ C) (hQ : exp ((1+δ)*y) ≤ Q) (hx : 2*Q ≤ exp (4*y)) :
    exp ((δ-σ)*y)/C ≤ Q/((n*t:ℕ):ℝ) ∧ Q/((n*t:ℕ):ℝ) ≤ exp (4*y) := by
  have hp := (exp_pos _).trans_le hQ
  rw [Nat.cast_mul]
  constructor
  · have hc : 0 < C := (by exact_mod_cast ht : (0:ℝ) < t).trans_le ht'
    rw [div_le_div_iff₀ hc (by positivity)]
    calc
      _ ≤ exp ((δ-σ)*y) * (exp ((1+σ)*y)*C) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hu ht' (by positivity) (exp_pos _).le) (exp_pos _).le
      _ = exp ((1+δ)*y)*C := by rw [← mul_assoc,← exp_add]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right hQ hc.le
  exact (div_le_self hp.le (by exact_mod_cast Nat.mul_pos hn ht)).trans (by linarith)

theorem in_box_mul (ht : 0 < t) (hQ : 0 < Q) (hr : Q/t < r) (hu : (r:ℝ) ≤ 2*(Q/t)) :
    t*r ∈ box Q := by
  have hp : (0:ℝ) < t := by exact_mod_cast ht
  rw [mem_box hQ.le,Nat.cast_mul,mul_comm (t:ℝ)]
  rw [← mul_div_assoc] at hu
  exact ⟨(div_lt_iff₀ hp).mp hr,(le_div_iff₀ hp).mp hu⟩

theorem count_lower (hn : 0 < n) (ht : 0 < t) (ht' : (t:ℝ) ≤ C) (hg : 0 ≤ u)
    (hu : (n:ℝ)*u ≤ exp y) (hy : 0 < y) (hQ : 0 < Q) (hρ : 0 < ρ₀) :
    ρ₀/C*(Q/y)*u ≤ exp y*(ρ₀*(Q/((n*t:ℕ):ℝ)/y)) := by
  have hc : 0 < C := (by exact_mod_cast ht : (0:ℝ) < t).trans_le ht'
  rw [Nat.cast_mul]
  calc
    _ ≤ ρ₀/t*(Q/y)*u := by gcongr
    _ = ((n:ℝ)*u)*(ρ₀*(Q/(n*t:ℝ)/y)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (by positivity)

end
end
end ConductorCutoffs.Signs
