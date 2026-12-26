module

public import ConductorCutoffs.Concentration
public import ConductorCutoffs.TransitionLower

/-! # From a restricted moment to a probability of moduli -/

namespace ConductorCutoffs.Concentration
open Real Finset Filter Primes Profiles
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι α : Type*} {l : Filter α} {Y X W F G : α → ℝ} {ν : Profile ι}
    {K : Set (Profile ι)} {m : α → Set (Profile ι) → ℝ}
    {r t y c U V p a : ℝ} {b : ι → ℝ}
open FreeNumerator FreeNumerator.Conduct Tilted
variable {q : ℝ} {A : ℕ → Prop} {z : Data} {u : Region}
variable {Q : α → ℝ} {J : α → ℕ → Prop} {Z : α → Data} {T : α → Region}

def weight (P : Classes ι) (y q t : ℝ) (A : ℕ → Prop) (z : Data) (u : Region)
    (K : Set (Profile ι)) :=
  ∑ n ∈ Transition.selected P y q A K, (boundary (exp y) q z u n)^(Transition.exponent t y)

def observed (P : Classes ι) (y q t : ℝ) (A : ℕ → Prop) (z : Data) (u : Region)
    (K : Set (Profile ι)) :=
  Transition.moment (Transition.selected P y q A K) q (Transition.exponent t y)
    (boundary (exp y) q z u)

variable {P : Classes ι}

theorem weight_nn (hq : 0 ≤ q) : 0 ≤ weight P y q t A z u K :=
  sum_nonneg fun _ _ ↦ rpow_nonneg (boundary_nn (exp_pos y).le hq _ _ _) _

theorem observed_nn (hq : 0 ≤ q) : 0 ≤ observed P y q t A z u K :=
  rpow_nonneg (div_nonneg (weight_nn hq) hq) _

theorem probability (hy : 1 < y) (ht : 0 ≤ t) (hq : 0 < q) :
    (observed P y q t A z u K / observed P y q t A z u Set.univ)^Transition.r t y =
      weight P y q t A z u K / weight P y q t A z u Set.univ := by
  have hp := Transition.r_pos hy ht
  have he (O : Set (Profile ι)) :
      observed P y q t A z u O ^ Transition.r t y = weight P y q t A z u O / q := by
    change ((weight P y q t A z u O / q) ^ (2/Transition.exponent t y)) ^ _ = _
    rw [Transition.exponent_eq,show 2/(2*Transition.r t y) = (Transition.r t y)⁻¹ by
      field_simp, Real.rpow_inv_rpow (div_nonneg (weight_nn hq.le) hq.le) hp.ne']
  rw [div_rpow (observed_nn hq.le) (observed_nn hq.le),he,he,div_div_div_cancel_right₀ hq.ne']

theorem weight_pos (hy : 1 < y) (ht : 0 ≤ t) (hq : 0 < q)
    (hp : 0 < observed P y q t A z u K) : 0 < weight P y q t A z u K := by
  refine lt_of_le_of_ne (weight_nn hq.le) fun hh ↦ ?_
  have he : 0 < Transition.exponent t y := by
    rw [Transition.exponent_eq]
    exact mul_pos (by norm_num) (Transition.r_pos hy ht)
  change 0 < (weight P y q t A z u K / q) ^ (2/Transition.exponent t y) at hp
  rw [← hh,zero_div,zero_rpow (by positivity)] at hp
  exact lt_irrefl _ hp

structure Valid (y q : ℝ) (z : Data) (u : Region) : Prop where
  low : 1 ≤ q
  high : q ≤ (exp y)^3
  data : z.Ok (exp y) ((exp y)^2) q
  region : u.Ok (exp y) ((exp y)^2) q

theorem Valid.pos (h : Valid y q z u) : 0 < q := zero_lt_one.trans_le h.low

variable [Fintype ι] [Nonempty ι]

theorem restricted_gap (hy : Tendsto Y l atTop) (ht : 0 ≤ t)
    (hv : ∀ᶠ i in l, Valid (Y i) (Q i) (Z i) (T i))
    (hc : IsClosed K) (ho : optimum P t ∉ K) (J : α → ℕ → Prop) :
    limsup (fun i ↦ logRate (Y i) (observed P (Y i) (Q i) t (J i) (Z i) (T i) K)) l <
      value P t := by
  refine lt_of_le_of_lt (rate_upper hy (fun R hr ↦ ?_)) (away P hc ho)
  filter_upwards [hv,hy.eventually (Transition.closed_estimate P ht hc hr)] with i v h
  exact h v.low v.high v.data v.region (J i)

/-- The asserted concentration of moduli for every sequence reaching the
sharp exponent. No lower bound on Q beyond one is needed in this implication. -/
theorem moduli (hy : Tendsto Y l atTop) (ht : 0 ≤ t)
    (hv : ∀ᶠ i in l, Valid (Y i) (Q i) (Z i) (T i))
    (hs : Sharp l Y (fun i ↦ observed P (Y i) (Q i) t (J i) (Z i) (T i) Set.univ) (value P t)) :
    Concentrated l Y (fun i ↦ weight P (Y i) (Q i) t (J i) (Z i) (T i)) (optimum P t) := by
  have he := hy.eventually (eventually_gt_atTop 1)
  constructor
  · filter_upwards [he,hv,hs.pos hy] with i hi v h
    exact weight_pos hi ht v.pos h
  intro K hc ho
  have hm := hs.ratio hy (restricted_gap hy ht hv hc ho J)
  have hp : ∀ᶠ i in l, 1/2 ≤ Transition.r t (Y i) := by
    filter_upwards [hy.eventually (Signs.order_range ht)] with i h
    rw [Transition.exponent_eq] at h
    linarith [h.1]
  refine (hm.power hy ?_ hp).mono ?_
  · filter_upwards [hv] with i h
    exact div_nonneg (observed_nn h.pos.le) (observed_nn h.pos.le)
  filter_upwards [he,hv] with i h v
  exact (probability h ht v.pos).ge

end
end
end ConductorCutoffs.Concentration
