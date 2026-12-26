module

public import ConductorCutoffs.TauWeights
public import ConductorCutoffs.BlockEstimate

/-! # The expense of the character side of a dyadic block

In this section Z is the common logarithmic allowance. The completely
multiplicative tilt in Lemma 3.2 is the constant function one.
-/

namespace ConductorCutoffs.Proj
open Finset FreeNumerator Real Sieve

@[expose] public section
noncomputable section

variable {a k : ℕ} {X Q N R Z : ℝ} {β : ℕ → ℂ}
    {κ : Type*} {T : Finset κ} {I : ℕ → κ → Finset ℕ}

def factor (N R : ℝ) := N^2 * (1/R+R/N)

theorem factor_nn (hn : 0 ≤ N) (hr : 0 ≤ R) : 0 ≤ factor N R :=
  by unfold factor; positivity

theorem band_cost {V : ℝ} (p : Logs X Z) (h : RangeData X Q N R β T I)
    (a j : ℕ) {w : ℕ → ℝ} (hv' : V ≤ Z^j)
    (he : restricted (fun _ ↦ True) Q R (tau a) w β T I / Q ≤
      V * D₁ X (tau a) (fun _ ↦ 1) * D₂ N (tau a) (fun _ ↦ 1) * N^2 * (1/R+R/N)) :
    ∑ q ∈ box Q, B q R (tau a) w β T (I q) ≤
      Z^(j + 2^(a+1) + 2^(a+1) : ℕ) * Q * factor N R := by
  have hn := h.n
  have hq := h.q
  have hr := h.r
  have hn' := D₁_nonneg X (tau_weight a) flat
  have hn'' := D₂_nonneg N (tau a) (fun _ ↦ 1)
  have hz := p.pos
  have hh : V * D₁ X (tau a) (fun _ ↦ 1) * D₂ N (tau a) (fun _ ↦ 1) ≤
      Z^(j + 2^(a+1) + 2^(a+1) : ℕ) := by
    rw [pow_add,pow_add]
    exact mul_le_mul (mul_le_mul hv' (D₁_tau p a) hn' (by positivity))
      (D₂_tau p h.nx a) hn'' (by positivity)
  have hh' := mul_le_mul_of_nonneg_right hh
    (factor_nn (by linarith : 0 ≤ N) (by linarith : 0 ≤ R))
  rw [restricted, show (box Q).filter (fun _ ↦ True) = box Q by simp] at he
  rw [factor,← mul_assoc] at hh'
  refine ((div_le_iff₀ hq).mp (he.trans hh')).trans_eq ?_
  unfold factor
  ring

def ordinary (a : ℕ) := 3 + 2^(a+1) + 2^(a+1)
def weightedLoss (a k : ℕ) := ((1 + (k-1) + 2^k) + (2^k+2)) + 2^(a+1) + 2^(a+1)

theorem band_one (p : Logs X Z) (h : RangeData X Q N R β T I) (a : ℕ) :
    ∑ q ∈ box Q, B q R (tau a) (fun _ ↦ 1) β T (I q) ≤
      Z^ordinary a * Q * factor N R := by
  have hh := log_nonneg (show 1 ≤ 2*X by linarith [p.x])
  refine band_cost p h a 3 ?_
    (induction_one (fun _ ↦ True) (tau_weight a) flat h)
  rw [show 3 = 1+2 from rfl, pow_add, pow_one]
  exact mul_le_mul (p.extra (by norm_num)) (pow_le_pow_left₀ (by positivity) p.l _)
    (by positivity) p.pos.le

theorem band_tau (p : Logs X Z) (h : RangeData X Q N R β T I) (a : ℕ)
    (hk : 0 < k) (hn' : N ≤ R ^ (2 - (k:ℝ)⁻¹ : ℝ)) :
    ∑ q ∈ box Q, B q R (tau a) divisorCount β T (I q) ≤
      Z^weightedLoss a k * Q * factor N R := by
  have hh := log_nonneg (show 1 ≤ 2*X by linarith [p.x])
  have hz := p.pos
  refine band_cost p h a ((1+(k-1)+2^k)+(2^k+2)) ?_
    (induction_tau (fun _ ↦ True) (tau_weight a) flat h hk hn')
  rw [pow_add Z,pow_add Z,pow_add Z,pow_one]
  have h2 := p.extra (by norm_num : (2:ℝ) ≤ 2^20)
  gcongr
  · exact p.extra (by norm_num)
  · exact p.l

end
end
end ConductorCutoffs.Proj
