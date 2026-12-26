module

public import ConductorCutoffs.MovingSieve

/-! # Lemma 3.2 with constants and independent inclusion of allowed moduli

The input W is supported on allowed integers. Removing further
moduli from the outside sum never increases the bound. The dependence
on W and Z is only through the two quantities in the article.
-/

namespace ConductorCutoffs.Sieve
open Finset FreeNumerator Real

@[expose] public section
noncomputable section

variable {W Z w : ℕ → ℝ} {X R Q N B C : ℝ} {κ : Type*}
    {T : Finset κ} {I : ℕ → κ → Finset ℕ} {β : ℕ → ℂ} {k : ℕ}

/-- Only the length and disjointness assumptions needed by Lemma 3.2. -/
structure RangeData (X Q N R : ℝ) (β : ℕ → ℂ) (T : Finset κ)
    (I : ℕ → κ → Finset ℕ) : Prop where
  q : 0 < Q
  qx : Q ≤ X
  n : 1 ≤ N
  nx : N ≤ X
  r : 1/2 ≤ R
  rq : R ≤ 2*Q
  intervals : Tree.Separate N (box Q) T I
  coeff : l2 (box N) β^2 ≤ N

def restricted (A : ℕ → Prop) [DecidablePred A] (Q R : ℝ) (W w : ℕ → ℝ)
    (β : ℕ → ℂ) (T : Finset κ) (I : ℕ → κ → Finset ℕ) :=
  ∑ q ∈ box Q with A q, ∑ f ∈ box R with f ∣ q, w f *
    (W (q/f) * ∑ i ∈ T, packetSq β (I q i) f q)

theorem restricted_le (A : ℕ → Prop) [DecidablePred A] (hW : Weight W)
    (hw : ∀ f ∈ box R, 0 ≤ w f) (Q : ℝ) (β : ℕ → ℂ) (T : Finset κ)
    (I : ℕ → κ → Finset ℕ) :
    restricted A Q R W w β T I ≤ moving Q R W w β T I := by
  refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q hq _ ↦ sum_nonneg fun f hf ↦ ?_
  obtain ⟨hf,hd⟩ := mem_filter.mp hf
  exact mul_nonneg (hw f hf) (mul_nonneg
    (hW.nn (Nat.div_pos (Nat.le_of_dvd (pos_box hq) hd) (pos_box hf)))
    (sum_nonneg fun _ _ ↦ packet_nn ..))

theorem induction_of_primitive (A : ℕ → Prop) [DecidablePred A] (hW : Weight W)
    (hZ : Tilt Z) (h : RangeData X Q N R β T I)
    (hw : ∀ f ∈ box R, 0 ≤ w f) (hb : 0 ≤ B) (hb' : PrimitiveBound N R B w)
    (hB : B ≤ C * (N + R^2)) :
    restricted A Q R W w β T I / Q ≤
      16 * C * (1+log (2*X))^2 * D₁ X W Z * D₂ N W Z * N^2 * (1/R+R/N) := by
  have hn := zero_lt_one.trans_le h.n
  have hr : 0 < R := lt_of_lt_of_le (by norm_num) h.r
  have hq := h.q
  have hc := commonCost_nn hW hZ hq.le hr.le hb X N
  have he := (restricted_le A hW hw Q β T I).trans
    (moving_sieve hW hZ hq.le h.qx hr h.n h.nx hw hb hb' h.intervals β)
  refine (div_le_div_of_nonneg_right he hq.le).trans ?_
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.coeff
    (mul_nonneg (by positivity) hc)) hq.le) ?_
  have h₁ := D₁_nonneg X hW hZ
  have h₂ := D₂_nonneg N W Z
  unfold commonCost
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hB (by positivity)) h₂) (by positivity)) hn.le) hq.le) ?_
  exact le_of_eq (by field_simp; ring)

/-- Lemma 3.2 with unit conductor weight. -/
theorem induction_one (A : ℕ → Prop) [DecidablePred A] (hW : Weight W)
    (hZ : Tilt Z) (h : RangeData X Q N R β T I) :
    restricted A Q R W (fun _ ↦ 1) β T I / Q ≤
      896 * (1+log (2*X))^2 * D₁ X W Z * D₂ N W Z * N^2 * (1/R+R/N) := by
  have hn := h.n
  have hr := h.r
  refine (induction_of_primitive (C := 56) A hW hZ h (fun _ _ ↦ zero_le_one)
    (by positivity) (primitive_one (by linarith) (by linarith)) (by nlinarith)).trans_eq ?_
  ring

theorem log_factor (h : RangeData X Q N R β T I) :
    0 ≤ log ⌊2*R⌋₊ ∧ 1 + log ⌊2*R⌋₊ ≤ 2*(1+log (2*X)) := by
  have hx := h.n.trans h.nx
  have hr : 1 ≤ (⌊2*R⌋₊:ℝ) :=
    Nat.one_le_cast.mpr (Nat.le_floor (by push_cast; linarith [h.r]))
  have hl : (⌊2*R⌋₊:ℝ) ≤ (2*X)^2 :=
    (Nat.floor_le (by linarith [h.r])).trans (by nlinarith [h.rq,h.qx])
  have hh := log_le_log (zero_lt_one.trans_le hr) hl
  rw [log_pow] at hh
  push_cast at hh
  exact ⟨log_nonneg hr,by linarith⟩

theorem tauPrice_le (h : RangeData X Q N R β T I) (k : ℕ) :
    tauPrice k R ≤ (2^(k-1)*(2*(1+log (2*X)))^(2^k : ℕ)*128) * (N + R^2) := by
  have hp := log_factor h
  rw [tauPrice,mul_assoc _ (128:ℝ)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith [hp.1]) hp.2 _) (by positivity))
      (by linarith [h.n]) (by positivity) (by
        have hpos : 0 ≤ 2*(1+log (2*X)) := by linarith [hp.1,hp.2]
        exact mul_nonneg (by positivity) (pow_nonneg hpos _))

/-- Lemma 3.2 with divisor weight and logarithmic exponent 2^k + 2. -/
theorem induction_tau (A : ℕ → Prop) [DecidablePred A] (hW : Weight W)
    (hZ : Tilt Z) (h : RangeData X Q N R β T I)
    (hk : 0 < k) (hn' : N ≤ R ^ (2 - (k:ℝ)⁻¹ : ℝ)) :
    restricted A Q R W divisorCount β T I / Q ≤
      (2048 * 2^(k-1) * 2^(2^k : ℕ)) * (1+log (2*X))^(2^k+2 : ℕ) *
        D₁ X W Z * D₂ N W Z * N^2 * (1/R+R/N) := by
  have hn := h.n
  have hr := h.r
  have hl := (log_factor h).1
  refine (induction_of_primitive A hW hZ h (fun _ _ ↦ divisorCount_nn _)
    (by unfold tauPrice; positivity)
    (primitive_tau (by linarith) hk (by linarith) hn') (tauPrice_le h k)).trans_eq ?_
  rw [mul_pow (2:ℝ) (1+_),pow_add]
  ring

end
end
end ConductorCutoffs.Sieve
