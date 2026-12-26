module

public import ConductorCutoffs.BlockPrice

/-! # The three choices of weights in the comparison theorem -/

namespace ConductorCutoffs.Proj
open Finset FreeNumerator Real Sieve

@[expose] public section
noncomputable section

variable {a q : ℕ} {X Q M R Y Z ε G : ℝ} {β α : ℕ → ℂ}
    {κ : Type*} {T : Finset κ} {I J : κ → Finset ℕ}

theorem B_nn (q : ℕ) (R : ℝ) (a : ℕ) (β : ℕ → ℂ) (T : Finset κ)
    (I : κ → Finset ℕ) (w : ℕ → ℝ) (hw : ∀ f, 0 ≤ w f) :
    0 ≤ B q R (tau a) w β T I :=
  sum_nonneg fun _ _ ↦ mul_nonneg (hw _) (mul_nonneg (tau_nn ..) (packet_nonneg ..))

theorem charge_tau (a s : ℕ) : charge (tau a) s ≤ tau (a+1) s := by
  calc
    _ ≤ ∑ _ ∈ s.divisors, tau a s := sum_le_sum fun _ hd ↦ tau_le
        (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd) _
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,tau,tau,pow_succ']
      rfl

theorem B_charge (q : ℕ) (R : ℝ) (a : ℕ) (β : ℕ → ℂ) (T : Finset κ)
    (I : κ → Finset ℕ) :
    B q R (charge (tau a)) (fun _ ↦ 1) β T I ≤
      B q R (tau (a+1)) (fun _ ↦ 1) β T I :=
  sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (charge_tau ..) (packet_nonneg ..)) zero_le_one

theorem B_absorb (q : ℕ) (R : ℝ) (β : ℕ → ℂ) (T : Finset κ)
    (I : κ → Finset ℕ) :
    divisorCount q * B q R (tau 1) (fun _ ↦ 1) β T I ≤
      B q R (tau 2) divisorCount β T I := by
  rw [B,mul_sum]
  refine sum_le_sum fun f hf ↦ ?_
  have hd := (mem_filter.mp hf).2
  have he := divisorCount_submul f (q/f)
  rw [Nat.mul_div_cancel' hd] at he
  rw [one_mul,tau,tau,pow_one,sq,← mul_assoc,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (divisorCount_nn _)) (packet_nonneg ..)

def cost (Z M R Y G : ℝ) := Z^3 * ((M+Y*G)*M*(R/Y))

theorem cost_nn (hz : 0 ≤ Z) (hm : 0 ≤ M) (hr : 0 ≤ R) (hy : 0 ≤ Y) (hg : 0 ≤ G) :
    0 ≤ cost Z M R Y G := by unfold cost; positivity

theorem cost_mul (p : Logs X Z) (hm : 0 ≤ M) (hr : 0 ≤ R) (hy : 0 ≤ Y)
    (hg : 0 ≤ G) :
    (56*M+8*Y*G)*M * (2*Z^2*(R/Y)) ≤ cost Z M R Y G := by
  have hz := p.pos
  have he : 56*M+8*Y*G ≤ 56*(M+Y*G) := by nlinarith [mul_nonneg hy hg]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hm)
    (by positivity : 0 ≤ 2*Z^2*(R/Y))).trans ?_
  calc
    _ = 112 * Z^2 * ((M+Y*G)*M*(R/Y)) := by ring
    _ ≤ _ := by
      rw [cost,pow_succ' Z 2]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (p.extra (by norm_num)) (by positivity)) (by positivity)

theorem weighted_choice (p : Logs X Z) (h : Grids.Chunks M α T J)
    (h0 : 0 < q) (hq : (q:ℝ) ≤ 2*X) (hr : 0 < R) (hy : 0 < Y)
    (hε : 0 ≤ ε) (ha : 2 ≤ a) (he : 1 ≤ 2^a*ε) (hg : (q:ℝ)^ε ≤ G)
    (c : ℕ) (F D : ℝ) (β : ℕ → ℂ) (I : κ → Finset ℕ) :
    ‖block q c F D R Y α β T I J‖^2 ≤
      cost Z M R Y G * B q R (tau (a+1)) (fun _ ↦ 1) β T I := by
  have hm := zero_le_one.trans h.size
  have hg' := (rpow_nonneg (Nat.cast_nonneg q) ε).trans hg
  have hw (s) (hs : s ∈ q.divisors) := tau_pos a (Nat.pos_of_mem_divisors hs)
  refine (estimate p hr.le hy h0 hq hw ..).trans ?_
  rw [← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (B_charge ..)
    (mul_nonneg (first_nn h0 hw ..) (by positivity))) ?_
  apply mul_le_mul_of_nonneg_right _ (B_nn _ _ _ _ _ _ _ (fun _ ↦ zero_le_one))
  refine le_trans ?_ (cost_mul p hm hr.le hy.le hg')
  refine mul_le_mul_of_nonneg_right ((Grids.grid_cover h h0 hy.le hε ha he).trans ?_)
    (by positivity)
  gcongr

theorem unweighted_choice (p : Logs X Z) (h : Grids.Chunks M α T J)
    (h0 : 0 < q) (hq : (q:ℝ) ≤ 2*X) (hr : 0 < R) (hy : 0 < Y)
    (c : ℕ) (F D : ℝ) (β : ℕ → ℂ) (I : κ → Finset ℕ) :
    ‖block q c F D R Y α β T I J‖^2 ≤
      cost Z M R Y 1 * (divisorCount q * B q R (tau 1) (fun _ ↦ 1) β T I) := by
  have hm := zero_le_one.trans h.size
  have hw (s) (hs : s ∈ q.divisors) := tau_pos 0 (Nat.pos_of_mem_divisors hs)
  refine (estimate p hr.le hy h0 hq hw ..).trans ?_
  rw [← mul_assoc,mul_left_comm _ (divisorCount q),← mul_assoc (divisorCount q)]
  refine le_trans (mul_le_mul_of_nonneg_left (B_charge q R 0 ..)
    (mul_nonneg (first_nn h0 hw ..) (by positivity))) ?_
  apply mul_le_mul_of_nonneg_right _ (B_nn _ _ _ _ _ _ _ (fun _ ↦ zero_le_one))
  have he : tau 0 = fun _ ↦ 1 := funext fun _ ↦ pow_zero _
  rw [he]
  refine (mul_le_mul_of_nonneg_right (Grids.parseval h hy.le q)
    (by positivity : 0 ≤ 2*Z^2*(R/Y))).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (divisorCount_nn _)
  simpa only [mul_one] using cost_mul p hm hr.le hy.le (by norm_num : (0:ℝ) ≤ 1)

end
end
end ConductorCutoffs.Proj
