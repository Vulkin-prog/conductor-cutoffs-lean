module

public import ConductorCutoffs.TiltedGrid
public import ConductorCutoffs.EulerSecond
public import ConductorCutoffs.BlockMean

/-! # Moving the test from the modulus to the complementary factor -/

namespace ConductorCutoffs.Tilted
open Real Finset Filter FreeNumerator Sieve Proj
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {X N M F D V R Y L Q C U T₁ T₂ : ℝ} {w v : ℕ → ℝ} {q f : ℕ} {κ : Type*}
    {α β : ℕ → ℂ} {T : Finset κ} {I J : κ → Finset ℕ}
    {A : ℕ → Prop} [DecidablePred A]

structure Prices (A : ℕ → Prop) [DecidablePred A] (w v : ℕ → ℝ) (X N V T₁ T₂ : ℝ) : Prop where
  down : ∀ {q d : ℕ}, 0 < q → A q → d ∣ q → A d
  hw : Tilt w
  hv : Tilt v
  t1 : 0 < T₁
  t2 : 0 < T₂
  first : ∀ {f : ℕ}, 0 < f → (f:ℝ) ≤ 2*V → Euler.J w f * v f ≤ T₁
  second : D₁ X (Euler.induced A w v) Euler.Z * D₂ N (Euler.induced A w v) Euler.Z ≤ T₂

def mask (A : ℕ → Prop) [DecidablePred A] (v : ℕ → ℝ) (C : ℝ) (q : ℕ) :=
  if A q then v q / C else 0

variable (h : Prices A w v X N V T₁ T₂)
include h

theorem Prices.support (hq : 0 < q) :
    0 ≤ mask A v (T₁*T₂) q :=
  ite_nonneg (div_nonneg (h.hv.pos hq).le (mul_pos h.t1 h.t2).le) le_rfl

theorem Prices.move (hq : 0 < q) (ha : A q) (hf : 0 < f) (hV : (f:ℝ) ≤ 2*V) (hd : f ∣ q) :
    v q * (Euler.J w q * charge w (q/f)) ≤ T₁ * Euler.induced A w v (q/f) := by
  have hs := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd) hq
  have he : v q = v f * v (q/f) := by rw [← h.hv.mul hf hs,Nat.mul_div_cancel' hd]
  have hu : Euler.J w q ≤ Euler.J w f * Euler.J w (q/f) := by
    simpa only [Nat.mul_div_cancel' hd] using (Euler.J_weight h.hw).sub hf hs
  have hp := h.hv.pos hf
  have hp' := h.hv.pos hs
  have hw := h.hw.pos hs
  have hj := (Euler.J_weight h.hw).nn hs
  rw [he,charge_eq h.hw hs,Euler.induced,ite_eq_left (h.down hq ha (Nat.div_dvd_of_dvd hd))]
  calc
    _ ≤ v f * v (q/f) * (Euler.J w f * Euler.J w (q/f) * (w (q/f)*Euler.J w (q/f))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (by positivity)) (by positivity)
    _ = (Euler.J w f * v f) * (w (q/f) * Euler.J w (q/f)^2 * v (q/f)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h.first hf hV) (by positivity)

theorem Prices.transfer (hq : 0 < q) (hr : 0 < R) (hu : R ≤ V)
    (β : ℕ → ℂ) (T : Finset κ) (I : κ → Finset ℕ) :
    mask A v (T₁*T₂) q * (Euler.J w q * B q R (charge w) (fun _ ↦ 1) β T I) ≤
      B q R (Euler.induced A w v) (fun _ ↦ 1) β T I / T₂ := by
  have ht := h.t2
  have ht' := h.t1
  rw [mask]
  split
  next ha =>
    rw [B,B,mul_sum,mul_sum,Finset.sum_div]
    refine sum_le_sum fun f hf ↦ ?_
    obtain ⟨hl,hd⟩ := mem_filter.mp hf
    have hh := h.move hq ha (pos_box hl) ((le_box hr.le hl).trans (by linarith)) hd
    rw [one_mul,one_mul]
    have hp := mul_le_mul_of_nonneg_right hh (packet_nonneg q β T I f)
    field_simp
    linarith
  next =>
    rw [zero_mul]
    exact div_nonneg (B_pos hq
      (Euler.induced_weight h.down h.hw h.hv).nn R β T I) ht.le

theorem Prices.block_bound (p : Logs X L) (hl : Grids.Chunks M α T J)
    (h0 : 0 < q) (hq : (q:ℝ) ≤ 2*X) (hr : 0 < R) (hy : 0 < Y) (hu : R ≤ V)
    (c : ℕ) (F D : ℝ) (β : ℕ → ℂ) (I : κ → Finset ℕ) :
    mask A v (T₁*T₂) q * ‖block q c F D R Y α β T I J‖^2 ≤
      cost L M R Y 1 * (B q R (Euler.induced A w v) (fun _ ↦ 1) β T I / T₂) := by
  refine (mul_le_mul_of_nonneg_left (basic p hl h.hw h0 hq hr hy ..) (h.support h0)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.transfer h0 hr hu β T I)
    (cost_nn p.pos.le (zero_le_one.trans hl.size) hr.le hy.le zero_le_one)

end
end
end ConductorCutoffs.Tilted
