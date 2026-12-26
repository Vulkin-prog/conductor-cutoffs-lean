module

public import ConductorCutoffs.AtomEstimate
public import ConductorCutoffs.IncidenceNorm

/-! # Domination of a restricted block by the incidence operator -/

namespace ConductorCutoffs.Restricted
open Finset FreeNumerator FreeNumerator.Conduct Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Proj

variable {X Z M R Y Q : ℝ} {q f d : ℕ} {α β : ℕ → ℂ}
    {κ : Type*} {T : Finset κ} {I J : κ → Finset ℕ} {b : ℕ → ℝ}

def retained (A : Set ℕ) (Q R : ℝ) :=
  (box R).filter (fun f : ℕ ↦ f ∈ A ∧ (f:ℝ) ≤ 2*Q)

theorem den_count (hq : 0 < q) (hf : f ∣ q) (Y : ℝ) :
    ((denominators q f Y).card:ℝ) ≤ divisorCount (q/f) := by
  have he := denom_charge hq (W := fun _ ↦ 1) (fun _ _ ↦ one_pos) hf Y
  have hs : denominators q f Y = q.divisors.filter (fun d ↦ d ∈ box Y ∧ f ∣ d) := by
    simp [denominators,dens,filter_filter,and_comm]
  rw [hs]
  simpa only [charge,sum_const,nsmul_eq_mul,mul_one,divisorCount] using he

theorem single [NeZero q] (p : Logs X Z) (h : Grids.Chunks M α T J)
    (hr : 0 ≤ R) (hy : 0 < Y) (hf : f ∈ box R) (hd : f ∣ q)
    (hx : (q:ℝ) ≤ 2*X) (hb : 0 ≤ b f)
    (hp : Proj.packet q β T I f ≤ divisorCount (q/f) * b f ^ 2)
    (c : ℕ) (F D : ℝ) :
    ‖∑ d ∈ denominators q f Y, chunk q c F D f d α β T I J‖ ≤
      √(cost Z M R Y 1) * (edge q f * b f) := by
  have hm := zero_le_one.trans h.size
  have hc := cost_nn p.pos.le hm hr hy.le zero_le_one
  have hu := NeZero.pos q
  have ht := divisorCount_one_le (Nat.div_pos (Nat.le_of_dvd hu hd) (pos_box hf))
  have hdv := divisorCount_nn (q/f)
  let C := √(cost Z M R Y 1)
  have he (d : ℕ) (hh : d ∈ denominators q f Y) :
      ‖chunk q c F D f d α β T I J‖ ≤ C * (divisorCount (q/f) * b f) := by
    apply le_of_sq_le_sq _ (by unfold C; positivity)
    rw [mul_pow,mul_pow,show C^2 = cost Z M R Y 1 from sq_sqrt hc]
    obtain ⟨hh,ht'⟩ := mem_filter.mp hh
    refine (chunk_bound p h hr hy hf (mem_filter.mp hh).1 ht' hx ..).trans
      (mul_le_mul_of_nonneg_left (hp.trans ?_) hc)
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ ht (by decide)) (sq_nonneg _)
  refine (norm_sum_le ..).trans ((sum_le_sum he).trans ?_)
  rw [sum_const,nsmul_eq_mul,edge,ite_eq_left hd,tau]
  refine (mul_le_mul_of_nonneg_right (den_count hu hd Y) (by unfold C; positivity)).trans_eq ?_
  unfold C
  ring

def blockSum (A : Set ℕ) (q c : ℕ) (F D R Y : ℝ) (α β : ℕ → ℂ) (T : Finset κ)
    (I J : κ → Finset ℕ) :=
  ∑ f ∈ conductors A q R, ∑ d ∈ denominators q f Y, chunk q c F D f d α β T I J

theorem to_incidence (p : Logs X Z) (h : Grids.Chunks M α T J)
    (hr : 0 ≤ R) (hy : 0 < Y) (hq : 0 < q) (hq' : (q:ℝ) ≤ 2*Q)
    (hx : Q ≤ X) (hb : ∀ f, 0 ≤ b f)
    (hp : ∀ f : ℕ, f ∣ q → Proj.packet q β T I f ≤ divisorCount (q/f) * b f ^ 2)
    (A : Set ℕ) (c : ℕ) (F D : ℝ) :
    ‖blockSum A q c F D R Y α β T I J‖^2 ≤
      cost Z M R Y 1 * inc (retained A Q R) b q ^ 2 := by
  let : NeZero q := ⟨hq.ne'⟩
  have hc := cost_nn p.pos.le (zero_le_one.trans h.size) hr hy.le zero_le_one
  have hs : conductors A q R ⊆ retained A Q R := by
    intro f hf
    obtain ⟨hh,hf⟩ := mem_filter.mp hf
    obtain ⟨hd,ha⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨hf,ha,(Nat.cast_le.mpr (Nat.divisor_le hd)).trans hq'⟩
  have ht (f : ℕ) (hf : f ∈ conductors A q R) :
      ‖∑ d ∈ denominators q f Y, chunk q c F D f d α β T I J‖ ≤
        √(cost Z M R Y 1) * (edge q f * b f) := by
    obtain ⟨hh,hf⟩ := mem_filter.mp hf
    have hd := Nat.dvd_of_mem_divisors (mem_filter.mp hh).1
    exact single p h hr hy hf hd (by linarith) (hb f) (hp f hd) c F D
  have he : ‖blockSum A q c F D R Y α β T I J‖ ≤
      √(cost Z M R Y 1) * inc (retained A Q R) b q := by
    refine (norm_sum_le ..).trans ((sum_le_sum ht).trans ?_)
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
      (fun f _ _ ↦ mul_nonneg ?_ (hb f))) (sqrt_nonneg _)
    exact ite_nonneg (tau_nn ..) le_rfl
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq (by rw [mul_pow,sq_sqrt hc])

end
end
end ConductorCutoffs.Restricted
