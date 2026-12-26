module

public import ConductorCutoffs.EulerPerturbation

/-! # Prime prices giving a completely multiplicative majorant -/

namespace ConductorCutoffs.Euler
open Finset Filter Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Primes Profiles
variable {ι : Type*} [Fintype ι] (P : Classes ι) (W : Trial ι) {p n : ℕ} {y : ℝ}

def cost (y : ℝ) (p : ℕ) := W.z * u (ray (point y p)) + offset P W y p

theorem cost_pos (y : ℝ) (p : ℕ) : 0 < cost P W y p := by
  unfold cost offset
  by_cases h : ∃ j, p ∈ P.primes j
  · obtain ⟨j,hj⟩ := h
    rw [readout_of_mem P hj]
    exact (W.tests j).pos _
  · rw [readout_of_none P h,add_zero]
    exact mul_pos W.pos (u_pos _)

theorem inv_cost {j : ι} (hp : p ∈ P.primes j) (y : ℝ) :
    (cost P W y p)⁻¹ = inverse (W.tests j) (point y p) := by
  rw [cost,offset,readout_of_mem P hp,inverse,one_div]

theorem cost_large (hy : 1 < y) (h : y < p) :
    cost P W y p = W.z * point y p + offset P W y p := by
  rw [cost,u,ray,Subtype.coe_mk,max_eq_right (point_ge hy h.le)]

theorem cost_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : ℝ) (p : ℕ), 1 < y → y < p → (cost P W y p)⁻¹ ≤ C := by
  choose D hd hu using fun j ↦ inverse_upper (W.tests j)
  have hz := W.pos
  have hn : 0 ≤ ∑ j, D j := sum_nonneg fun j _ ↦ (hd j).le
  refine ⟨W.z⁻¹ + ∑ j, D j,by positivity,fun y p hy h ↦ ?_⟩
  have hx := point_ge hy h.le
  by_cases ha : ∃ j, p ∈ P.primes j
  · obtain ⟨j,hj⟩ := ha
    rw [inv_cost P W hj]
    exact (hu j _ hx).trans ((div_le_self (hd j).le hx).trans
      ((single_le_sum (f := D) (fun i _ ↦ (hd i).le) (mem_univ j)).trans
        (le_add_of_nonneg_left (by positivity))))
  · rw [cost_large P W hy h,offset,readout_of_none P ha,add_zero]
    exact (inv_anti₀ hz (le_mul_of_one_le_right hz.le hx)).trans (le_add_of_nonneg_right hn)

def localPrice (y : ℝ) (p : ℕ) :=
  if (p:ℝ) ≤ y then √(p:ℝ) else max 1 (S y / cost P W y p)

def mainWeight (y : ℝ) := extend (localPrice P W y)

theorem price_small (hp : p.Prime) (h : (p:ℝ) ≤ y) :
    mainWeight P W y p = √(p:ℝ) := by
  rw [mainWeight,extend_prime _ hp,localPrice,ite_eq_left h]

theorem price_large (hp : p.Prime) (h : y < p) :
    mainWeight P W y p = max 1 (S y / cost P W y p) := by
  rw [mainWeight,extend_prime _ hp,localPrice,ite_eq_right (not_le.mpr h)]

theorem price_ge (y : ℝ) (p : ℕ) (hp : p.Prime) : 1 ≤ mainWeight P W y p := by
  rcases le_or_gt (p:ℝ) y with h|h
  · rw [price_small P W hp h]
    exact one_le_sqrt.mpr (by exact_mod_cast hp.pos)
  · rw [price_large P W hp h]
    exact le_max_left ..

theorem main_tilt (y : ℝ) : Tilt (mainWeight P W y) := by
  refine extend_tilt fun p hp ↦ ?_
  have h := price_ge P W y p hp
  rw [mainWeight,extend_prime _ hp] at h
  exact zero_lt_one.trans_le h

theorem price_upper :
    ∀ᶠ y : ℝ in atTop, ∀ p : ℕ, p.Prime → mainWeight P W y p ≤ √(p:ℝ) := by
  obtain ⟨C,_,hc⟩ := cost_uniform P W
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_sqrt_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop C)]
    with y hy hl p hp
  change C ≤ √(log y) at hl
  rcases le_or_gt (p:ℝ) y with h|h
  · exact (price_small P W hp h).le
  rw [price_large P W hp h,div_eq_mul_inv]
  refine max_le (one_le_sqrt.mpr (hy.trans h).le) ?_
  refine (mul_le_mul_of_nonneg_left ((hc y p hy h).trans hl) (S_pos hy).le).trans ?_
  rw [S_eq hy,div_mul_cancel₀ _ (sqrt_pos_of_pos (log_pos hy)).ne']
  exact sqrt_le_sqrt h.le

end
end
end ConductorCutoffs.Euler
