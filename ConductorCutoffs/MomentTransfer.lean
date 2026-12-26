module

public import ConductorCutoffs.RegionMean
import Mathlib.Analysis.MeanInequalities

/-! # Transferring a weighted square mean to lower moments -/

namespace ConductorCutoffs
open Finset Real FreeNumerator

@[expose] public section
noncomputable section

variable {X Q Z p r A B : ℝ} {w x : ℕ → ℝ}

theorem mixed_sum {ι : Type*} (T : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ T, 0 ≤ f i) (hg : ∀ i ∈ T, 0 ≤ g i) (hr : 0 < r) (hr' : r < 1) :
    ∑ i ∈ T, (f i)^r * (g i)^(1-r) ≤
      (∑ i ∈ T, f i)^r * (∑ i ∈ T, g i)^(1-r) := by
  have ht := sub_pos.mpr hr'
  have eh (a : ι → ℝ) (ha : ∀ i ∈ T, 0 ≤ a i) (s : ℝ) (hs : 0 < s) :
      ∑ i ∈ T, ((a i)^s)^s⁻¹ = ∑ i ∈ T, a i :=
    sum_congr rfl fun _ h ↦ rpow_rpow_inv (ha _ h) hs.ne'
  have he : HolderConjugate r⁻¹ (1-r)⁻¹ := by
    rw [holderConjugate_iff,inv_inv,inv_inv]
    exact ⟨(one_lt_inv₀ hr).mpr hr',by ring⟩
  have h := inner_le_Lp_mul_Lq_of_nonneg T he
    (fun _ hi ↦ rpow_nonneg (hf _ hi) r) (fun _ hi ↦ rpow_nonneg (hg _ hi) (1-r))
  rwa [eh f hf _ hr,eh g hg _ ht,one_div,one_div,inv_inv,inv_inv] at h

theorem interpolate_weight (hQ : 0 < Q) (hr : 1/2 ≤ r) (hr' : r < 1)
    (hx : ∀ i ∈ box Q, 0 ≤ x i) (hw : ∀ i ∈ box Q, 0 < w i)
    (hB : 1 ≤ B)
    (hf : ∑ i ∈ box Q, (w i)⁻¹ * (x i)^2 ≤ Q*A)
    (hg : ∑ i ∈ box Q, (w i)^(r/(1-r)) ≤ Q*B) :
    ((∑ i ∈ box Q, (x i)^(2*r)) / Q)^r⁻¹ ≤ A*B := by
  let f i := (w i)⁻¹ * (x i)^2
  let g i := (w i)^(r/(1-r))
  have hr0 : 0 < r := by linarith
  have ht := sub_pos.mpr hr'
  have hf' : ∀ i ∈ box Q, 0 ≤ f i := fun i hi ↦
    mul_nonneg (inv_nonneg.mpr (hw i hi).le) (sq_nonneg _)
  have hg' : ∀ i ∈ box Q, 0 ≤ g i := fun i hi ↦ rpow_nonneg (hw i hi).le _
  have ha := nonneg_of_mul_nonneg_right ((sum_nonneg hf').trans hf) hQ
  have hb := zero_le_one.trans hB
  have he : ∑ i ∈ box Q, (x i)^(2*r) = ∑ i ∈ box Q, (f i)^r * (g i)^(1-r) := by
    refine sum_congr rfl fun i hi ↦ ?_
    have hp := hw i hi
    have hu := hx i hi
    unfold f g
    rw [← rpow_mul hp.le, div_mul_cancel₀ _ ht.ne',mul_rpow (by positivity) (sq_nonneg _),
      inv_rpow hp.le,mul_comm _ (w i ^ r),← mul_assoc, mul_inv_cancel₀
        (rpow_pos_of_pos hp _).ne',one_mul, rpow_mul hu,rpow_two]
  have h : (∑ i ∈ box Q, (x i)^(2*r)) / Q ≤ A^r * B^(1-r) := by
    rw [he,div_le_iff₀ hQ]
    refine (mixed_sum _ f g hf' hg' hr0 hr').trans ?_
    refine (mul_le_mul (rpow_le_rpow (sum_nonneg hf') hf hr0.le)
      (rpow_le_rpow (sum_nonneg hg') hg ht.le)
      (rpow_nonneg (sum_nonneg hg') _) (by positivity)).trans_eq ?_
    rw [mul_rpow hQ.le ha,mul_rpow hQ.le hb,mul_mul_mul_comm,
      ← rpow_add hQ,add_sub_cancel, rpow_one,mul_comm]
  refine (rpow_le_rpow (div_nonneg (sum_nonneg fun _ hi ↦ rpow_nonneg (hx _ hi) _)
    hQ.le) h (by positivity : 0 ≤ r⁻¹)).trans ?_
  rw [mul_rpow (by positivity) (by positivity),rpow_rpow_inv ha hr0.ne',← rpow_mul hb]
  apply mul_le_mul_of_nonneg_left _ ha
  exact (rpow_le_rpow_of_exponent_le hB
    (by rw [← div_eq_mul_inv,div_le_iff₀ hr0]; linarith : (1-r)*r⁻¹ ≤ 1)).trans_eq
      (rpow_one _)

def divisorLoss (r : ℝ) : ℕ := 1 + 2^⌈r/(1-r)⌉₊

theorem mean_power (p : Logs X Z) (hq : 0 < Q) (hqx : Q ≤ X) (r : ℝ) :
    ∑ q ∈ box Q, divisorCount q ^ (r/(1-r)) ≤ Q * Z^divisorLoss r := by
  let a := ⌈r/(1-r)⌉₊
  have hz := p.pos
  have hh := Sieve.harm_upto p ((Sieve.box_upto Q).trans
    (Sieve.upto_mono (by linarith : 2*Q ≤ 2*X))) a
  calc
    _ ≤ ∑ q ∈ box Q, 2*Q*harmonicTerm a q := by
      refine sum_le_sum fun q h ↦ ?_
      have ht := pos_box h
      have hq' := le_box hq.le h
      have hd := divisorCount_nn q
      refine le_trans (rpow_le_rpow_of_exponent_le (divisorCount_one_le ht)
        (Nat.le_ceil (r/(1-r)))) ?_
      rw [rpow_natCast,harmonicTerm]
      change divisorCount q ^ a ≤ _
      rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
      exact mul_le_mul_of_nonneg_right hq' (by positivity)
    _ ≤ 2*Q * Z^(2^a : ℕ) := by rw [← mul_sum]; gcongr
    _ ≤ _ := by
      rw [divisorLoss,pow_add,pow_one,mul_comm (2:ℝ) Q,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (p.extra (by norm_num : (2:ℝ) ≤ 2^20)) (by positivity)) hq.le

end
end
end ConductorCutoffs
