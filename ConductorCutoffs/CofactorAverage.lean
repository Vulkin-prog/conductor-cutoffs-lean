module

public import ConductorCutoffs.WeightedLifts

/-! # Averaging the lift over the complementary factor

The support of E may omit entire prime families. The estimate holds
for nonnegative weights on primitive conductors without any uniform
upper bound on those weights.
-/

namespace ConductorCutoffs.Sieve
open Finset FreeNumerator FreeNumerator.Conduct
open scoped Classical

@[expose] public section
noncomputable section

variable {W Z : ℕ → ℝ} {Y X R Q : ℝ} {g f : ℕ}

theorem upto_mono (h : Y ≤ X) : upto Y ⊆ upto X := fun _ ha ↦
  mem_Ioc.mpr ⟨(mem_Ioc.mp ha).1, (mem_Ioc.mp ha).2.trans (Nat.floor_mono h)⟩

theorem box_upto (X : ℝ) : box X ⊆ upto (2*X) := fun _ ha ↦
  mem_Ioc.mpr ⟨pos_box ha, (mem_Ioc.mp ha).2⟩

theorem average_multiples (hW : Weight W) (hZ : Tilt Z)
    (hy : 0 ≤ Y) (hx : Y ≤ 2*X) (hg : 0 < g) :
    ∑ h ∈ upto (Y/g), E W Z (g*h) ≤ Y * D₁ X W Z * (E W Z g / g) := by
  have he := E_weight hW hZ
  have heg := he.nn hg
  have hsub : upto (Y/g) ⊆ upto (2*X) :=
    upto_mono ((div_le_self hy (Nat.one_le_cast.mpr hg)).trans hx)
  let c := Y * (E W Z g / g)
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    _ ≤ ∑ h ∈ upto (Y/g), c * (E W Z h / h) := by
      refine sum_le_sum fun h hh ↦ ?_
      have hp := upto_pos hh
      have hb := ((mem_upto (by positivity)).mp hh).2
      have hn := he.nn hp
      refine (he.sub hg hp).trans ?_
      have h' : (0:ℝ) < h := by positivity
      have ht : 1 ≤ Y / g / h := (one_le_div h').mpr hb
      refine (le_mul_of_one_le_left (mul_nonneg heg hn) ht).trans_eq ?_
      unfold c
      ring
    _ = c * ∑ h ∈ upto (Y/g), E W Z h / h := (mul_sum ..).symm
    _ ≤ c * D₁ X W Z := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      hsub (fun _ hh _ ↦ div_nonneg (he.nn (upto_pos hh)) (Nat.cast_nonneg _))) hc
    _ = _ := by unfold c; ring

def divisorPrice (W Z : ℕ → ℝ) (g : ℕ) := Z g * E W Z g / g

theorem price_nn (hW : Weight W) (hZ : Tilt Z) (hg : 0 < g) : 0 ≤ divisorPrice W Z g :=
  div_nonneg (mul_nonneg (hZ.pos hg).le ((E_weight hW hZ).nn hg)) (Nat.cast_nonneg _)

theorem cofactor_average (hW : Weight W) (hZ : Tilt Z)
    (hy : 0 ≤ Y) (hx : Y ≤ 2*X) (A : ℕ → ℝ) (hA : ∀ g, 0 ≤ A g) :
    ∑ s ∈ upto Y, E W Z s * ∑ g ∈ s.divisors with Squarefree g, Z g * A g ≤
      Y * D₁ X W Z * ∑ g ∈ upto (2*X) with Squarefree g, divisorPrice W Z g * A g := by
  have hc := mul_nonneg hy (D₁_nonneg X hW hZ)
  simp_rw [sum_filter,mul_sum]
  rw [split_factors hy (fun s g ↦ E W Z s * (if Squarefree g then Z g * A g else 0))]
  refine (sum_le_sum_of_subset_of_nonneg (f := fun g ↦ Y * D₁ X W Z *
    (if Squarefree g then divisorPrice W Z g * A g else 0)) (upto_mono hx) (fun g hg _ ↦
      mul_nonneg hc (ite_nonneg (mul_nonneg (price_nn hW hZ (upto_pos hg)) (hA _))
        le_rfl))).trans' ?_
  refine sum_le_sum fun g hg ↦ ?_
  by_cases hh : Squarefree g
  · simp only [hh,ite_true,← sum_mul]
    have hp := upto_pos hg
    refine (mul_le_mul_of_nonneg_right (average_multiples hW hZ hy hx hp)
      (mul_nonneg (hZ.pos hp).le (hA g))).trans_eq ?_
    unfold divisorPrice
    ring
  · simp [hh]

theorem averaged_conductor (hW : Weight W) (hZ : Tilt Z)
    (hq : 0 ≤ Q) (hx : Q ≤ X) (hr : 0 < R) (hf : f ∈ box R)
    (β : ℕ → ℂ) (I : Finset ℕ) :
    ∑ q ∈ box Q with f ∣ q, W (q/f) * packetSq β I f q ≤
      (2*Q/R) * D₁ X W Z * ∑ g ∈ upto (2*X) with Squarefree g,
        divisorPrice W Z g * primitiveSq (sieved β g) I f := by
  have hp := pos_box hf
  have ht : 2*Q / f ≤ 2*X :=
    (div_le_self (by positivity) (Nat.one_le_cast.mpr hp)).trans (by linarith)
  have hfr : 2*Q / f ≤ 2*Q/R :=
    div_le_div_of_nonneg_left (by positivity) hr ((mem_box hr.le).mp hf).1.le
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (box_upto Q)) ?_) ?_
  · intro q hq _
    obtain ⟨hq,hf⟩ := mem_filter.mp hq
    have hu := upto_pos hq
    exact mul_nonneg (hW.nn (Nat.div_pos (Nat.le_of_dvd hu hf) hp)) (packet_nn ..)
  refine (sum_le_sum fun q hq ↦ weighted_packet hW hZ
    (upto_pos (mem_filter.mp hq).1) (mem_filter.mp hq).2 β I).trans ?_
  rw [sum_upto_mul (by positivity : 0 ≤ 2*Q) hp]
  simp only [Nat.mul_div_cancel_left _ hp]
  refine (cofactor_average hW hZ (by positivity) ht (fun g ↦ primitiveSq (sieved β g) I f)
    (fun _ ↦ prim_nn ..)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hfr (D₁_nonneg X hW hZ))
    (sum_nonneg fun _ hg ↦ mul_nonneg
      (price_nn hW hZ (upto_pos (mem_filter.mp hg).1)) (prim_nn ..))

end
end
end ConductorCutoffs.Sieve
