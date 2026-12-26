module

public import ConductorCutoffs.SignExponential
public import ConductorCutoffs.ProfileSelection

/-! # Open sets of empirical profiles at the extended lengths -/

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

variable [Fintype ι] [Nonempty ι]

theorem selected_lower (P : Classes ι) (ha : a ≠ 0) (ht : 0 ≤ t) (hd : 0 < δ)
    (hb : 1 < B) (hθ : θ < 1) (hs : 0 < σ) (hσ : θ+σ < 1) (hσ' : σ < δ) (he : 0 < η)
    (hr : R₀ + t*(mass ν + η + η) < R₁) (C K : ℝ) :
    ∀ᶠ y : ℝ in atTop, ∀ {M Q : ℝ} {J : ℕ → Prop} {s : Finset ℕ} {O : Set (Profile ι)},
      Window C δ y M Q → SignChoice J → Allowed M s → Selected P ν O y B θ σ η R₁ K →
      Witness a M y Q (Transition.exponent t y) s (family P a y Q J O) (exp (R₀*S y)) := by
  obtain ⟨κ,hk,hf⟩ := frame P ha hb hθ hσ K
  let c := saving B σ
  have hc : 0 < c := saving_pos (zero_lt_one.trans hb) hs
  obtain ⟨W,hw,hm⟩ := mean P ha hb hσ' he θ κ c
  obtain ⟨r,h₁,h₂⟩ := exists_between (show R₀ < R₁ - t*(mass ν + η + η) by linarith)
  have h₃ : r + t*(mass ν + η + η) < R₁ := by linarith
  filter_upwards [hf,hm,exponential P hθ hk hc C h₁,maximum P θ c hk he,order_range ht,
    price ht hw h₃,width C]
    with y hf hm hx hh hp hpr hy M Q J s O w hJ hu hsel
  obtain ⟨d,D,γ,H,hS⟩ := hsel
  let b := system P a M D y σ d γ
  have f : Frame P θ κ c b := hf H w.lower (hy w).1
  have hR := family_range b P J O (w.one hd.le f.yp.le) w.high
  have hmean := hm f rfl rfl (fun n hn p hp ↦ (H.factors n hn p hp).2)
    hS hJ w.low (hy w).2
  refine hx f w.integral w.whole hR w.upper hp.1 hp.2 ?_ hu
  refine mean_to_norm hR.pos (zero_lt_one.trans_le hp.1) hp.2 (exp_pos _).le
    (exp_pos _) (fun q _ ↦ amplitude_nn b Q q)
    (fun q hq ↦ hh f hR.pos hR.high H.peak q (hR.subset hq)) ?_
  exact hpr.trans ((mul_le_mul_of_nonneg_left H.keep
    (div_nonneg hw.le (pow_nonneg f.yp.le _))).trans hmean)

/-- The lower estimate is simultaneous in both lengths, the squarefree sign
choice and every prescribed eligible support of the first sequence. -/
theorem open_estimate (P : Classes ι) (ha : a ≠ 0) (ht : 0 ≤ t) (hd : 0 < δ)
    (hi : InBudget ν) (ho : IsOpen O) (ho' : ν ∈ O) (hr : R₀ < magnitude P.b ν - t*mass ν)
    (C : ℝ) :
    ∀ᶠ y : ℝ in atTop, ∀ {M Q : ℝ} {J : ℕ → Prop} {s : Finset ℕ},
      Window C δ y M Q → SignChoice J → Allowed M s →
      Witness a M y Q (Transition.exponent t y) s (family P a y Q J O) (exp (R₀*S y)) := by
  obtain ⟨r,h₁,h₂⟩ := exists_between (show R₀+t*mass ν < magnitude P.b ν by linarith)
  have he := sub_pos.mpr h₁
  have hp : 0 < 2*(t+1) := by positivity
  obtain ⟨B,θ,σ,η,K,hb,_,hθ,hs,hσ,hσ',hη,hη',_,hw⟩ := selection P hi ho ho' h₂
    (lt_min hd (div_pos he hp))
  have hh := (lt_div_iff₀ hp).mp (lt_min_iff.mp hη').2
  have h₃ : R₀ + t*(mass ν + η + η) < r := by linarith
  filter_upwards [hw,selected_lower P ha ht hd hb hθ hs hσ (lt_min_iff.mp hσ').1 hη h₃ C K]
    with y hw hh M Q J s w hj hu
  exact hh w hj hu hw

end
end
end ConductorCutoffs.Signs
