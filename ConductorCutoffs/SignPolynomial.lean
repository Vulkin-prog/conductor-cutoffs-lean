module

public import ConductorCutoffs.SignSingleton

/-! # A single lower bound for all orders between one and two -/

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

theorem squared_cost (hC : 0 < C) (hD : 0 < D) (hy : 0 < y)
    (hu : C/(y^3*√y) ≤ D*y*√y*u) : (C/D)^2/y^10 ≤ u^2 := by
  have he := pow_le_pow_left₀ (by positivity) hu 2
  rw [div_pow,mul_pow,mul_pow,mul_pow,mul_pow,sq_sqrt hy.le] at he
  rw [div_le_iff₀ (by positivity)] at he
  rw [div_pow,div_div,div_le_iff₀ (by positivity)]
  exact he.trans_eq (by ring)

variable [Fintype ι] [Nonempty ι]

theorem uniform_lower (P : Classes ι) (ha : a ≠ 0) (hd : 0 < δ) (C : ℝ) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ y : ℝ in atTop, ∀ {M Q p : ℝ} {J : ℕ → Prop} {s : Finset ℕ},
      Window C δ y M Q → SignChoice J → Allowed M s → 1 ≤ p → p ≤ 2 →
      Witness a M y Q p s (family P a y Q J Set.univ) (k/y^10) := by
  let σ := min (δ/2) (1/4)
  have hs : 0 < σ := lt_min (by positivity) (by norm_num)
  have hh : σ < δ := (min_le_left ..).trans_lt (by linarith)
  have hw : 1/2+σ < 1 := by linarith [show σ ≤ 1/4 from min_le_right ..]
  obtain ⟨κ,hk,hf⟩ := frame P ha (show (1:ℝ)<2 by norm_num) (by norm_num : (1:ℝ)/2<1) hw 1
  obtain ⟨W,hW,hm⟩ := mean P ha (show (1:ℝ)<2 by norm_num) hh one_pos (1/2) κ 1
  let A := 4/κ*(10/(1-1/2))^2
  have hA : 0 < A := by unfold A; norm_num; positivity
  have hB := div_pos hW (sqrt_pos_of_pos hA)
  obtain ⟨D,ζ,hD,hz,hT⟩ := transfer P (show (1:ℝ)/2<1 by norm_num) hk one_pos C 1
  refine ⟨_,sq_pos_of_pos (div_pos hB hD),?_⟩
  filter_upwards [hf,hm,price_uniform hW hA,uniform_input hB,hT,limit_ge hz,
    singleton_spread,width C,eventually_gt_atTop 1]
    with y hf hm he h₀ hT hl ht hy hy' M Q p J s w hj hu hp hp'
  have H := singleton_choice P hy' hs
  let b := system P a M 1 y σ {1} (fun _ ↦ 1)
  have f : Frame P (1/2) κ 1 b := hf H w.lower (hy w).1
  have hR := family_range b P J Set.univ (w.one hd.le f.yp.le) w.high
  have hmean := hm f rfl rfl (fun n hn q hq ↦ (H.factors n hn q hq).2)
    (O := Set.univ) (fun _ _ _ _ _ _ _ ↦ trivial) hj w.low (hy w).2
  have he' : 1 ≤ close b.s b.γ y b.σ 1 := by simpa [b,system] using H.keep
  have h₁ := (he hp).trans ((le_mul_of_one_le_right
    (div_nonneg hW.le (pow_nonneg f.yp.le 3)) he').trans hmean)
  have hm' : ∀ q ∈ box Q, amplitude b Q q ≤ A*y := fun q hq ↦
    f.singleton_max rfl (by simp [b,system]) ht hR.pos hR.high hq
  have h₂ := mean_to_norm hR.pos (zero_lt_one.trans_le hp) hp' (by positivity)
    (mul_pos hA f.yp) (fun _ _ ↦ amplitude_nn b Q _) (fun q hq ↦ hm' q (hR.subset hq)) h₁
  obtain ⟨ω,τ,hω,hτ,hx⟩ := hT f w.whole hR w.upper hp hp' (h₀.trans h₂) hu.1 hu.2
  exact create f hR w.whole w.integral hl hω hτ (squared_cost hB hD f.yp (h₂.trans hx))

end
end
end ConductorCutoffs.Signs
