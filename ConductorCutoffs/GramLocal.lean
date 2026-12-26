module

public import ConductorCutoffs.GramWeighted
public import ConductorCutoffs.EulerLemma

/-! # The sharp upper estimate on a single open set of profiles -/

namespace ConductorCutoffs.Gram
open Real Finset Filter
open scoped Matrix.Norms.L2Operator
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Primes Profiles Euler FreeNumerator
variable {ι : Type*} [Fintype ι] (P : Classes ι) {s t : Finset ℕ} {d : ℕ} {y R ε : ℝ}

structure Allowed (y : ℝ) (s : Finset ℕ) : Prop where
  range : Range s ⌊exp y⌋₊
  classes : ∀ d ∈ s, P.admissible d

variable {P}

omit [Fintype ι] in
theorem Allowed.subset (hs : Allowed P y s) (h : t ⊆ s) : Allowed P y t :=
  ⟨hs.range.subset h,fun d hd ↦ hs.classes d (h hd)⟩

omit [Fintype ι] in
theorem Allowed.upper (hs : Allowed P y s) (hd : d ∈ s) : (d:ℝ) ≤ exp y :=
  (Nat.le_floor_iff (exp_pos y).le).mp (hs.range _ hd).2

theorem Allowed.budget (hs : Allowed P y s) (hy : 1 < y) (hd : d ∈ s) :
    InBudget (emp P y d) :=
  unit_budget P (hs.range _ hd).1 (hs.classes _ hd) hy (hs.upper hd)

theorem weighted_sum (hs : Allowed P y s) (W : Trial ι) (x : ℕ → ℝ) :
    form s x ≤ matrixCost P W y * ∑ d ∈ s, x d ^ 2 * J (mainWeight P W y) d := by
  refine weighted hs.range (main_tilt P W y)
    (fun _ h ↦ (mem_Ioc.mp (mem_filter.mp h).1).1) ?_ x
  intro j _ d hd
  obtain ⟨ha,hb⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨slice_pos hs.range hd,(Nat.div_le_self d j).trans
    (hs.range _ ha).2⟩, P.down (hs.range _ ha).1 (hs.classes d ha) (Nat.div_dvd_of_dvd hb)⟩

variable (P)

theorem local_form (W : Trial ι) (R : ℝ) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ {s : Finset ℕ}, Allowed P y s →
      (∀ d ∈ s, objective P.b (emp P y d) W < R) →
        ∀ x : ℕ → ℝ, form s x ≤ exp ((R+2*ε)*S y) * energy s x := by
  filter_upwards [matrix_cost P W he,firstEuler P W he,eventually_gt_atTop 1]
    with y hm hj hy s hs hu x
  refine (weighted_sum hs W x).trans ?_
  have hnn : 0 ≤ ∑ d ∈ s, x d ^ 2 * J (mainWeight P W y) d :=
    sum_nonneg fun d hd ↦ mul_nonneg (sq_nonneg _)
      ((J_weight (main_tilt P W y)).nn (hs.range d hd).1)
  refine (mul_le_mul_of_nonneg_right hm hnn).trans ?_
  rw [energy,mul_sum,mul_sum]
  refine sum_le_sum fun d hd ↦ ?_
  have h := hj (hs.range d hd).1 (hs.upper hd)
  have he' : J (mainWeight P W y) d ≤
      exp ((W.z+ε)*S y + S y * pairing (emp P y d) W) := by
    rw [exp_add]
    rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at h
    exact h
  have hobj := mul_le_mul_of_nonneg_right (hu d hd).le (S_pos hy).le
  unfold objective at hobj
  rw [mul_left_comm, mul_comm _ (x d ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left he' (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith

end
end
end ConductorCutoffs.Gram
