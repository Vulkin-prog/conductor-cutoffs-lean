module

public import ConductorCutoffs.SignWitness

/-! # Preserving a strict exponential threshold in the transfer -/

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
open Cube
variable {R : ℕ → ℕ → ℕ → ℝ} {β : ℕ → ℝ} {ω τ : Sample}
variable {ζ : ℝ}
variable {α : ℕ → ℝ}
variable {J : Finset ℕ} {u₁ v₁ : ℕ → ℝ} {w₁ W₁ : ℝ} {p' : ℝ}
variable {wgt Z Y₁ : ℕ → ℝ} {a₁ a₂ : ℝ}
variable {p₀ : ℝ}
open FreeNumerator.Conduct
variable {C : ℝ} {z : FreeNumerator.Conduct.Data} {U : Region}
variable {t R₀ R₁ : ℝ}
open Profiles hiding pairing gap score
open Cells
variable {O : Set (Profile ι)} {ν : Profile ι} {J₀ : ℕ → Prop}

theorem price_after (hw : D^2*y^3 ≤ exp ((R₁-R₀)*S y))
    (h : exp (R₁*S y/2) ≤ D*y*√y*u) (hy : 0 < y) : exp (R₀*S y) ≤ u^2 := by
  have he := pow_le_pow_left₀ (exp_pos _).le h 2
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt hy.le,show D^2*y^2*y = D^2*y^3 by ring,
    sq,← exp_add,add_halves] at he
  refine le_of_mul_le_mul_left ?_ (exp_pos ((R₁-R₀)*S y))
  rw [← exp_add,show (R₁-R₀)*S y+R₀*S y=R₁*S y by ring]
  exact he.trans (mul_le_mul_of_nonneg_right hw (sq_nonneg _))

theorem exponential (P : Classes ι) (hθ : θ < 1) (hk : 0 < κ) (hc : 0 < c) (C : ℝ)
    (hr : R₀ < R₁) :
    ∀ᶠ y : ℝ in atTop, ∀ {b : System y} {T : Finset ℕ} {Q p : ℝ} {s : Finset ℕ},
      Frame P θ κ c b → IntegralLength (exp y) → IntegralLength b.M →
      Range b T Q → b.M ≤ exp y * exp (C*S y) → 1 ≤ p → p ≤ 2 →
      exp (R₁*S y/2) ≤ lp T Q p (fun q ↦ √(amplitude b Q q)) →
      Allowed b.M s → Witness b.a b.M y Q p s T (exp (R₀*S y)) := by
  obtain ⟨D,ζ,_,hζ,h⟩ := transfer P hθ hk hc C (-(R₁/2))
  filter_upwards [h,limit_ge hζ,power_small (D^2) 3 (sub_pos.mpr hr)]
    with y H hl hw b T Q p s f hv hm R hM h₁ h₂ hh ha
  have he : exp (- -(R₁/2)*S y) ≤ lp T Q p (fun q ↦ √(amplitude b Q q)) := by
    rwa [neg_neg,div_mul_eq_mul_div]
  obtain ⟨x,τ,hx,ht,hp⟩ := H f hm R hM h₁ h₂ he ha.1 ha.2
  exact create f R hm hv hl hx ht (price_after hw (hh.trans hp) f.yp)

end
end
end ConductorCutoffs.Signs
