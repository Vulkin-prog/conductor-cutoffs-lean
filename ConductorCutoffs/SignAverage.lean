module

public import ConductorCutoffs.SignCross

/-! # A polynomially precise lower bound for the mean in (Amean) -/

namespace ConductorCutoffs.Signs
open Real Finset Filter ArithmeticFunction PrimeVariance
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {d e f g j k l m n p q r x z : ℕ} {a : ℤ} {X Y M N V Q D : ℝ}
open FreeNumerator Resonator Primes
variable {F G : ℕ → ℝ} {y B θ σ η K c A r' : ℝ} {s : Finset ℕ} {γ : ℕ → ℝ}
variable {ι : Type*} {P : Classes ι}
variable {L T : Finset ℕ} {u v w δ ε ρ κ : ℝ} {a₀ : ℕ}
variable {b : System y} {ξ : ℝ}
open Profiles hiding gap
open Cells
variable {O : Set (Profile ι)} {J : ℕ → Prop} {i t u₁ w₁ : ℕ} {C : ℝ}
variable {ρ₀ : ℝ}

def reward (ρ ρ₀ : ℝ) (p : ℕ) := ρ^2 * ρ₀ / (16*(p:ℝ)^2)

theorem reward_pos (hr : 0 < ρ) (hr' : 0 < ρ₀) (hp : 0 < p) : 0 < reward ρ ρ₀ p := by
  unfold reward
  positivity

theorem Frame.amp_average (h : Frame P θ κ c b) (H : Cover b T p Q η ρ₀)
    (hp : p.Prime) (hb : (p:ℝ) ≤ y) (hr : 0 < ρ)
    (hQ : 0 < Q) (hs : T ⊆ box Q) (ht : ∀ q ∈ box Q, ρ*(b.M/y) ≤ Mq b q) :
    reward ρ ρ₀ p / y^3 * Resonator.close b.s b.γ y b.σ η ≤
      (∑ q ∈ T, amplitude b Q q) / Q := by
  have hc := h.cp
  have hv := h.yp
  have h₀ := hp.pos
  have hh : multiple T p ⊆ T := filter_subset ..
  rw [le_div_iff₀ hQ]
  calc
    _ = ((ρ/(2*y))^2/b.count/(4*(p:ℝ)^2)) *
        (b.count * (ρ₀*(Q/y)*Resonator.close b.s b.γ y b.σ η)) := by
      unfold reward
      field_simp
      ring
    _ ≤ _ * (exp y * ∑ q ∈ multiple T p, loadSum b q) :=
      mul_le_mul_of_nonneg_left (h.cross H) (by positivity)
    _ = ∑ q ∈ multiple T p, ((ρ/(2*y))^2/b.count * (exp y/(4*(p:ℝ)^2)*loadSum b q)) := by
      rw [← mul_sum,← mul_sum];ring
    _ ≤ ∑ q ∈ multiple T p, amplitude b Q q :=
      sum_le_sum fun q hq ↦ h.amp_bottom hQ (hs (hh hq)) hp hb (mem_filter.mp hq).2
        hr (ht q (hs (hh hq)))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hh (fun q _ _ ↦ amplitude_nn ..)

theorem mean [Fintype ι] [Nonempty ι] (P : Classes ι) (ha : a ≠ 0) (hb : 1 < B)
    (hd : σ < δ) (hη : 0 < η) (θ κ c : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℝ in atTop, ∀ {b : System y} {Q : ℝ} {J : ℕ → Prop}
      {O : Set (Profile ι)}, Frame P θ κ c b → b.a = a → b.σ = σ →
      (∀ n ∈ b.s, ∀ r ∈ n.primeFactors, (r:ℝ) ≤ y^B) →
      (∀ d ∈ b.s, Stable P y (2*η) O d) → SignChoice J →
      exp ((1+δ)*y) ≤ Q → 2*Q ≤ exp (4*y) →
      C/y^3 * Resonator.close b.s b.γ y b.σ η ≤
        (∑ q ∈ family P a y Q J O, amplitude b Q q) / Q := by
  obtain ⟨p,j,H⟩ := anchors P ha
  have ht := H.product.pos
  have ht' : (0:ℝ) < (↑(p*j:ℕ):ℝ) := by exact_mod_cast ht
  obtain ⟨ρ₀,hρ₀,hr⟩ := supply P B hd ht'
  obtain ⟨ρ,hρ,hh⟩ := many_first P θ κ c
  refine ⟨_,reward_pos hρ (div_pos hρ₀ ht') H.left.pos,?_⟩
  filter_upwards [hr,hh,tiny hη,eventually_ge_atTop ((p*j:ℕ):ℝ)] with
    y hS hh hw hp b Q J O h ha' hs hs' hf hJ hQ hx
  subst a σ
  have hp' : (p:ℝ) ≤ y := (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ H.right.pos)).trans hp
  have hq := (exp_pos _).trans_le hQ
  refine h.amp_average (h.cover H hp hb hs' hf hw hQ hx hJ hρ₀ hS) H.left hp' hρ hq
    (fun q h ↦ (Transition.mem_selected.mp h).1.1) fun q hu ↦ hh h (pos_box hu) ?_
  exact (le_box hq.le hu).trans (hx.trans (exp_le_exp.mpr (by linarith [h.yp])))

end
end
end ConductorCutoffs.Signs
