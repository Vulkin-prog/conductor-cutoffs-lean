module

public import ConductorCutoffs.PrimeRestrictions

/-! # Uniform prime supply and exclusion of one collision -/

namespace ConductorCutoffs.Primes
open MeasureTheory Real Filter Finset
open scoped ENNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} {P : Set ℕ} {b x y z u v t A B C D θ σ δ η ε : ℝ} {n p q : ℕ}

theorem power_small (B : ℝ) (hd : 0 < δ) (hu : 0 < u) (hc : 0 < C) :
    ∀ᶠ y : ℝ in atTop, y^B < u * (exp (δ*y)/C) := by
  filter_upwards [eventually_gt_atTop 0,(isLittleO_rpow_exp_pos_mul_atTop B hd).bound
    (by positivity : 0 < u/C/2)] with y hy hh
  rw [norm_of_nonneg (rpow_nonneg hy.le B),norm_of_nonneg (exp_pos _).le] at hh
  refine hh.trans_lt ?_
  have h₀ : 0 < u * (exp (δ*y)/C) := by positivity
  convert half_lt_self h₀ using 1
  ring

theorem over_exp {P' : ℝ → Prop} (hx : ∀ᶠ x : ℝ in atTop, P' x) (hd : 0 < δ) (hc : 0 < C) :
    ∀ᶠ y : ℝ in atTop, ∀ x : ℝ, exp (δ*y)/C ≤ x → P' x := by
  obtain ⟨X,hX⟩ := eventually_atTop.1 hx
  have hh : Tendsto (fun y ↦ exp (δ*y)/C) atTop atTop :=
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hd)).atTop_div_const hc
  filter_upwards [hh.eventually (eventually_ge_atTop X)] with y hy x hx'
  exact hX x (hy.trans hx')

theorem Density.many (hd : Density P b) (hb : 0 < b) (hu : 0 < u) (hv : u < v)
    (hδ : 0 < δ) (hc : 0 < C) (ha : 0 < A) (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℝ in atTop, ∀ X : ℝ, exp (δ*y)/C ≤ X → X ≤ exp (A*y) →
      y^B < u*X ∧ 1 + c*(X/y) ≤ (between P (u*X) (v*X)).card := by
  let c := b*(v-u)/2/A/2
  have h₀ := sub_pos.mpr hv
  have hpos : 0 < c := by unfold c; positivity
  refine ⟨c,hpos,?_⟩
  filter_upwards [eventually_gt_atTop 1,
    over_exp ((eventually_gt_atTop 1).and (hd.supply hb hu hv)) hδ hc,
    power_small B hδ hu hc,power_small 1 hδ hpos hc]
    with y hy hh ht hs X hx hx'
  obtain ⟨hX,hH⟩ := hh X hx
  have hp := zero_lt_one.trans hy
  have hXp := zero_lt_one.trans hX
  refine ⟨ht.trans_le (mul_le_mul_of_nonneg_left hx hu.le),le_trans ?_ hH⟩
  have h₁ : 1 ≤ c*(X/y) := by
    rw [← mul_div_assoc,le_div_iff₀ hp,one_mul]
    rw [Real.rpow_one] at hs
    exact hs.le.trans (mul_le_mul_of_nonneg_left hx hpos.le)
  have h₂ := (log_le_iff_le_exp hXp).mpr hx'
  calc
    _ ≤ 2*(c*(X/y)) := by linarith
    _ = b*(v-u)/2 * (X/(A*y)) := by unfold c;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hXp.le (log_pos hX) h₂)
      (by positivity)

theorem Density.abundant (hd : Density P b) (hb : 0 < b) (hu : 0 < u) (hv : u < v)
    (hδ : 0 < δ) (hc : 0 < C) (ha : 0 < A) (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℝ in atTop, ∀ X : ℝ, exp (δ*y)/C ≤ X → X ≤ exp (A*y) →
      ∀ p : ℕ, y^B < u*X ∧ c*(X/y) ≤ ((between P (u*X) (v*X)).erase p).card := by
  obtain ⟨c,hc,H⟩ := hd.many hb hu hv hδ hc ha B
  refine ⟨c,hc,?_⟩
  filter_upwards [H] with y hy X hX hX' p
  obtain ⟨hh,h⟩ := hy X hX hX'
  refine ⟨hh,?_⟩
  let s := between P (u*X) (v*X)
  have hl : (s.card:ℝ) ≤ (s.erase p).card + 1 := by
    exact_mod_cast (show s.card ≤ (s.erase p).card + 1 from
      (card_le_card (show s ⊆ insert p (s.erase p) from fun i hi ↦ by
        by_cases he : i = p <;> simp [he,hi])).trans (card_insert_le ..))
  linarith [h.trans hl]

end
end
end ConductorCutoffs.Primes
