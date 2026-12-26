module

public import ConductorCutoffs.SignSupply

/-! # Counting the admissible moduli without a multiplicity loss -/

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

def Cover (b : System y) (T : Finset ℕ) (p : ℕ) (Q η ρ₀ : ℝ) :=
  ∀ l ∈ b.L, ∀ d ∈ b.s, ∀ e ∈ b.s, near y b.σ η d e →
    ρ₀ * (Q/y) * gcdKernel d e ≤ exp y * (carriers T p l d e).card

theorem Frame.cover [Fintype ι] (h : Frame P θ κ c b) (H : Anchor P b.a p j)
    (hu : ((p*j:ℕ):ℝ) ≤ y) (hb : 1 < B)
    (hs : ∀ n ∈ b.s, ∀ r ∈ n.primeFactors, (r:ℝ) ≤ y^B)
    (hw : ∀ d ∈ b.s, Stable P y (2*η) O d) (hη : 2 / S y^2 ≤ η)
    (hQ : exp ((1+δ)*y) ≤ Q) (hx : 2*Q ≤ exp (4*y)) (hJ : SignChoice J)
    (hρ : 0 < ρ₀) (hS : Supply P y B δ b.σ (↑(p*j:ℕ)) ρ₀) :
    Cover b (family P b.a y Q J O) p Q η (ρ₀/↑(p*j:ℕ)) := by
  intro l hl d hd e he hn
  have hp := (exp_pos _).trans_le hQ
  have h₁ := h.clean_base hd he hl
  obtain ⟨t,ht,ht',ht'',hg⟩ :=
    H.extend hu h.small h.offset h₁ (h.rough_base hd he hl) hJ
  have ht₀ := (Nat.cast_le (α := ℝ)).mpr ht'
  obtain ⟨hu₁,hu₂⟩ := supply_interval h₁.pos (h.base_upper hd hl hn) ht ht₀ hQ hx
  obtain ⟨E,hE,hz⟩ := hS _ hu₁ hu₂ l
  have he' : y ≤ y^B := by simpa using rpow_le_rpow_of_exponent_le h.hy.le hb.le
  have he₁ := Nat.mul_pos h₁.pos ht
  have hc : E.card ≤ (carriers (family P b.a y Q J O) p l d e).card := by
    refine card_le_card_of_injOn (fun r ↦ base d e l*t*r) ?_
      (fun r _ s _ hh ↦ Nat.eq_of_mul_eq_mul_left he₁ hh)
    intro r hr
    obtain ⟨hpr,had,hb',hno,hr₁,hr₂⟩ := hz r hr
    obtain ⟨hcl,hjl⟩ := hg r hpr had (he'.trans_lt hb') (h.extra_coprime hd he hl hs hpr hb' hno)
    exact h.complete hd he hl hn (hw d hd) hη hp hx ht (ht₀.trans hu) ht'' hpr hcl hjl
      (in_box_mul he₁ hp hr₁ hr₂)
  exact (count_lower h₁.pos ht ht₀ (gcdKernel_nonneg _ _) (h.kernel_weight hd he hl)
    h.yp hp hρ).trans (mul_le_mul_of_nonneg_left (hE.trans (Nat.cast_le.mpr hc)) (exp_pos y).le)

end
end
end ConductorCutoffs.Signs
