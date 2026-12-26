module

public import ConductorCutoffs.PrimitiveSelection

/-! # One primitive majorant shared across moduli -/

namespace ConductorCutoffs.Restricted
open Finset FreeNumerator FreeNumerator.Conduct Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {X N R Q Z : ℝ} {β : ℕ → ℂ} {κ : Type*}
    {T : Finset κ} {I : ℕ → κ → Finset ℕ} {f q : ℕ}

theorem packet_limit (hp : 0 < q) (hx : (q:ℝ) ≤ 2*X) (hf : f ∣ q)
    (β : ℕ → ℂ) (J : Finset ℕ) :
    packetSq β J f q ≤ divisorCount (q/f) * ∑ g ∈ upto (2*X), primitiveSq (sieved β g) J f := by
  have he := weighted_packet (tau_weight 0) flat hp hf β J
  have hu := E_tau (Nat.div_pos (Nat.le_of_dvd hp hf) (Nat.pos_of_dvd_of_pos hf hp)) 0
  simp only [tau,pow_zero,one_mul] at he
  simp only [tau,zero_add,pow_one] at hu
  refine he.trans (mul_le_mul hu (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ prim_nn ..))
    (sum_nonneg fun _ _ ↦ prim_nn ..) (divisorCount_nn _))
  intro g hg
  have hd := (mem_filter.mp hg).1
  exact (mem_upto ((Nat.cast_nonneg _).trans hx)).mpr ⟨Nat.pos_of_mem_divisors hd,
    (Nat.cast_le.mpr ((Nat.divisor_le hd).trans (Nat.div_le_self _ _))).trans hx⟩

theorem packet_at (hp : 0 < q) (hx : (q:ℝ) ≤ 2*X) (hf : f ∣ q)
    (β : ℕ → ℂ) (T : Finset κ) (J : κ → Finset ℕ) :
    Proj.packet q β T J f ≤ divisorCount (q/f) * powerAt X β T J f := by
  rw [powerAt,mul_sum]
  exact sum_le_sum fun _ _ ↦ packet_limit hp hx hf β _

theorem box_exists (hq : 1 ≤ Q) : (box Q).Nonempty := by
  refine ⟨⌊Q⌋₊+1,(mem_box (by linarith)).mpr ?_⟩
  push_cast
  exact ⟨Nat.lt_floor_add_one _,by linarith [Nat.floor_le (by linarith : 0 ≤ Q)]⟩

/-- Each conductor selects a possibly different modulus maximizing its
primitive energy. The interval estimate permits this free selection. -/
theorem majorant (p : Logs X Z) (hq : 1 ≤ Q) (h : RangeData X Q N R β T I) :
    ∃ b : ℕ → ℝ, (∀ f, 0 ≤ b f) ∧
      (∀ q ∈ box Q, ∀ f : ℕ, f ∣ q → Proj.packet q β T (I q) f ≤ divisorCount (q/f) * b f ^ 2) ∧
      ∑ f ∈ box R, b f ^ 2 ≤ Z^3 * (N+R^2) * divNorm N β := by
  have he (f : ℕ) := exists_max_image (box Q) (fun q ↦ powerAt X β T (I q) f) (box_exists hq)
  choose q₀ h₀ hm using he
  have ha : Tree.Separate N (box R) T (fun f ↦ I (q₀ f)) :=
    ⟨fun f _ ↦ h.intervals.interval _ (h₀ f),fun f _ ↦ h.intervals.uniq _ (h₀ f)⟩
  refine ⟨fun f ↦ √(powerAt X β T (I (q₀ f)) f),fun _ ↦ sqrt_nonneg _,?_,?_⟩
  · intro q hq' f hf
    rw [sq_sqrt (power_nn ..)]
    exact (packet_at (pos_box hq') ((le_box h.q.le hq').trans
      (by linarith [h.qx] : 2*Q ≤ 2*X)) hf β T (I q)).trans
        (mul_le_mul_of_nonneg_left (hm f q hq') (divisorCount_nn _))
  · simp only [sq_sqrt (power_nn ..)]
    exact power_bound p (by linarith [h.r]) h.n h.nx ha β

end
end
end ConductorCutoffs.Restricted
