module

public import ConductorCutoffs.ProfileSelection

/-! # The pointwise recipe for piecewise continuous densities -/

namespace ConductorCutoffs.Cells
open Real Finset Filter MeasureTheory Primes Profiles
open scoped ENNReal NNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} {P : Classes ι} {ν ξ : Profile ι} {y B ε δ η α θ : ℝ} {m n p : ℕ}
variable {t : Finset Cell} {k l : ι × Cell} {f : ι × Cell → ℝ}
open Resonator
variable {L : Finset (Probe ι)} {ρ r : ℝ} {a : Finset ℕ}
variable {G F : ι × Cell → ℝ → ℝ} {w : ι → ℝ → ℝ}

/-- Use a common partition, with independent continuous extensions from
the interiors. This includes arbitrary nonnegative step functions. -/
structure Regular (ν : Profile ι) (B δ : ℝ) (t : Finset Cell) (G : ι × Cell → ℝ → ℝ)
    : Prop extends Mesh B δ t where
  ac : ∀ j, (ν j : Measure Ray) ≪ length
  vanishes : ∀ j, ∀ᵐ x ∂length, B ≤ u x → g (ν j) x = 0
  represents : ∀ j i, i ∈ t → ∀ᵐ x ∂length, x ∈ i.region → g (ν j) x = G (j,i) (u x)
  cont : ∀ j i, i ∈ t → ContinuousOn (G (j,i)) (Set.Icc i.a i.b)
  positive : ∀ j i, i ∈ t → ∀ x ∈ Set.Icc i.a i.b, 0 ≤ G (j,i) x

theorem Regular.integrate (h : Regular ν B δ t G) (j : ι) (f : Ray → ℝ → ℝ)
    (hf : Integrable (fun x ↦ f x (g (ν j) x)) length) (h0 : ∀ x, f x 0 = 0) :
    (∫ x, f x (g (ν j) x) ∂length) =
      ∑ i ∈ t, ∫ x in i.region, f x (G (j,i) (u x)) ∂length := by
  have he : (∫ x in (cut B)ᶜ, f x (g (ν j) x) ∂length) = 0 := by
    refine integral_eq_zero_of_ae ((ae_restrict_iff' (cut_meas B).compl).mpr ?_)
    filter_upwards [h.vanishes j] with x hx hx'
    rw [hx (le_of_not_gt hx'),h0]
    rfl
  rw [← integral_add_compl (cut_meas B) hf,he,add_zero,h.toMesh.integral hf]
  refine sum_congr rfl fun i hi ↦ setIntegral_congr_ae i.meas ?_
  filter_upwards [h.represents j i hi] with x hx hx'
  rw [hx hx']

theorem Cell.area (i : Cell) (w : ℝ → ℝ) :
    Primes.area i.a i.b w = ∫ x in i.region, w (u x)/u x ∂length := by
  have he : i.region.indicator (fun x ↦ w (u x)/u x) =
      fun x : Ray ↦ (Set.Ico i.a i.b).indicator (fun z : ℝ ↦ w z / z) x.val :=
    funext fun _ ↦ Set.indicator_comp_right (s := Set.Ico i.a i.b)
      (g := fun z : ℝ ↦ w z / z) (Subtype.val : Ray → ℝ)
  have hi : Set.Ico i.a i.b ⊆ Set.Ici 1 := fun _ h ↦ i.one.trans h.1
  rw [← integral_indicator i.meas,he,length,
    integral_subtype_comap measurableSet_Ici ((Set.Ico i.a i.b).indicator (fun z : ℝ ↦ w z/z)),
    setIntegral_indicator measurableSet_Ico,Set.inter_eq_right.mpr hi,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le i.strict.le,Primes.area]

def tune (P : Classes ι) (G : ι × Cell → ℝ → ℝ) (k : ι × Cell) (x : ℝ) :=
  √(x*G k x/P.b k.1)

theorem Regular.tune_cont (h : Regular ν B δ t G) (P : Classes ι) (hk : k.2 ∈ t) :
    ContinuousOn (tune P G k) (Set.Icc k.2.a k.2.b) :=
  ((continuousOn_id.mul (h.cont _ _ hk)).div_const _).sqrt

theorem tune_gain {b z x : ℝ} (hb : 0 < b) (hx : 0 < x) (hz : 0 ≤ z) :
    b * (2 * √(x*z/b)/x) = 2 * √(b*z/x) := by
  rw [sqrt_div (mul_nonneg hx.le hz),sqrt_mul hx.le,sqrt_div (mul_nonneg hb.le hz),
    sqrt_mul hb.le]
  have hs := sqrt_pos_of_pos hb
  have hr := sqrt_pos_of_pos hx
  field_simp
  rw [sq_sqrt hb.le,sq_sqrt hx.le]
  ring

end
end
end ConductorCutoffs.Cells
