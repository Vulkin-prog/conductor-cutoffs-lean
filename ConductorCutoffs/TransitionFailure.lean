module

public import ConductorCutoffs.TransitionLonger

/-! # Failure of every logarithmic loss at the longer length -/

namespace ConductorCutoffs.Transition
open Real Finset Filter FreeNumerator FreeNumerator.Conduct Primes Profiles
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} {y Q t p ε δ R : ℝ} {T : Finset ℕ}
    {z : Data} {u : Region}
variable {a : ℤ} {A J : ℕ → Prop} {K : Data → Region → Prop} {s : Finset ℕ}
    {O : Set (Profile ι)} {ν : Profile ι}
open Tilted

variable {M V X : ℝ} {F : ℕ → ℂ}
variable {ξ c d w : ℝ} {k : ℕ}

theorem power_beats_log (hd : 0 < d) (c : ℝ) (k : ℕ) :
    ∀ᶠ y : ℝ in atTop, ∀ {M Q : ℝ}, Signs.Window 2 (1/2) y M Q →
      c * logarithm (M*(exp y)^2)^k < exp (d*S y) := by
  filter_upwards [Signs.width 2,eventually_ge_atTop (0:ℝ),
    S_top.eventually (Signs.const_small (c+1) (show 0 < d/2 by linarith)),
    Tilted.log_cost (by norm_num : (0:ℝ)<4) k (show 0 < d/2 by linarith)]
    with y hw hy hc hl M Q h
  have hv := one_le_exp_iff.mpr hy
  have hx := one_le_mul_of_one_le_of_one_le (hv.trans h.lower)
    (one_le_pow₀ hv : 1 ≤ (exp y)^2)
  have he : M*(exp y)^2 ≤ (exp y)^(4:ℝ) := by
    refine (mul_le_mul_of_nonneg_right (hw h).1 (sq_nonneg _)).trans_eq ?_
    rw [sq,← exp_mul,← exp_add,← exp_add]
    ring_nf
  have hp := (log_allowance hx).pos
  refine (mul_lt_mul_of_pos_right ((lt_add_one c).trans_le hc)
    (pow_pos hp k)).trans_le ?_
  exact (mul_le_mul_of_nonneg_left (hl _ hx he) (exp_pos _).le).trans_eq
    (by rw [← exp_add]; ring_nf)

theorem fails (ha : a ≠ 0) (hx : 0 < ξ) (hx' : ξ ≤ 2) (c : ℝ) (k : ℕ) :
    ∀ᶠ y : ℝ in atTop, Signs.IntegralLength (exp y) →
      ∀ {J : ℕ → Prop} {s : Finset ℕ}, SignChoice J → Signs.Allowed (longer y ξ) s →
      ∃ (z : Data) (u : Region),
        let M := longer y ξ
        let N := (exp y)^2
        let Q := √(M*N)
        z.Ok M N Q ∧ u.Ok M N Q ∧ Signs.Common a M y s z u ∧
        c * logarithm (M*N)^k * ConductorCutoffs.target (M*N) N (exp y) (exp y) <
          restrictedMean a M y Q J z u ^ 2 := by
  filter_upwards [longer_window hx hx',longer_excess ha hx hx' (show ξ/2 < ξ by linarith),
    power_beats_log (show 0 < ξ/2 by linarith) c k] with y hw h hl hy J s hj hs
  obtain ⟨z,u,hz,hu,hc,he⟩ := h hy hj hs
  have hm := (exp_pos y).trans_le (hw hy).lower
  have ht : 0 < ConductorCutoffs.target (longer y ξ*(exp y)^2) ((exp y)^2) (exp y) (exp y) := by
    rw [ConductorCutoffs.target,min_self,max_self]
    positivity
  exact ⟨z,u,hz,hu,hc,(mul_lt_mul_of_pos_right (hl (hw hy)) ht).trans_le he⟩

/-- Corollary 1.3. The sign of the Möbius function may be prescribed, and
any intermediate support between primes and the full interval is allowed. -/
theorem larger (ha : a ≠ 0) (hx : 0 < ξ) (hx' : ξ ≤ 2) (c : ℝ) (k : ℕ) :
    ∀ᶠ V : ℕ in atTop,
      let y := log (V:ℝ)
      let M : ℝ := ⌈(V:ℝ)*exp ((2-ξ)*S y)⌉₊
      let N := (V:ℝ)^2
      let Q := √(M*N)
      ∀ {J : ℕ → Prop} {s : Finset ℕ}, SignChoice J → Signs.Allowed M s →
      ∃ (z : Data) (u : Region), z.Ok M N Q ∧ u.Ok M N Q ∧ Signs.Common a M y s z u ∧
        c * logarithm (M*N)^k * ConductorCutoffs.target (M*N) N V V <
          ConductorCutoffs.moment (units a Q J) Q (M*N) 2 (discrepancy z u V V)^2 := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (fails ha hx hx' c k)]
    with V hv h
  have he := Real.exp_log (by exact_mod_cast hv : (0:ℝ) < V)
  intro y M N Q J s hj hs
  have ht := h ⟨V,he⟩ hj (s := s)
  simp only [Function.comp_apply,longer,restrictedMean,he] at ht
  exact ht hs

end
end
end ConductorCutoffs.Transition
