module

public import ConductorCutoffs.GramExtension
public import ConductorCutoffs.ProfileLimits

/-! # The open-set lower bound for all squarefree sign choices -/

namespace ConductorCutoffs.Gram
open Real Finset Filter ArithmeticFunction Primes Profiles Resonator Cells
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} {P : Classes ι} {ν : Profile ι} {O : Set (Profile ι)}
variable {m n p q k : ℕ} {a s : Finset ℕ} {x : ℕ → ℝ} {y B θ σ η r K D : ℝ} {A : ℕ → Prop}

variable [Fintype ι] [Nonempty ι]

theorem open_estimate (P : Classes ι) (hν : InBudget ν) (ho : IsOpen O) (ho' : ν ∈ O)
    (hr : r < magnitude P.b ν) :
    ∀ᶠ y : ℝ in atTop, ∀ {A : ℕ → Prop}, SignChoice A →
      exp (r*S y) ≤ spectral (restricted P y A O) := by
  obtain ⟨B,θ,σ,η,K,hb,_,hθ,_,_,_,he,_,_,hs⟩ :=
    selection P hν ho ho' hr one_pos
  obtain ⟨q,hq,hq',hq₀⟩ := P.large 0
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop (q:ℝ),tiny he,
    last_prime P hθ hq₀ B,hs] with y hy hu ht hl hs A hA
  obtain ⟨a,D,x,h,hw⟩ := hs
  obtain ⟨k,hk,hk'⟩ := sign_switch h hA hq
  obtain ⟨hk₀,hk₁,_,_⟩ := small_switch hq hq' hk
  obtain ⟨p,hp,hp',h₀,h₁,h₂⟩ := hl h.slice.lower h.D_upper hk₀ (by exact_mod_cast hk₁)
  have he' := embed h hw hy hb he ht hq hq' hu hk hp hp' h₀ h₁ h₂ (hk' p hp)
  exact h.full.trans (dilation (Nat.mul_pos hk₀ hp.pos) he' (allowed P y A O).range h.norm)

variable {α : Type*} {l : Filter α} {Y : α → ℝ} {a' : α → ℕ → Prop}

theorem open_lower (P : Classes ι) (hy : Tendsto Y l atTop)
    (ha : ∀ᶠ i in l, SignChoice (a' i)) (ho : IsOpen O) :
    (⨆ ν ∈ O, entropy P.b ν) ≤ liminf (fun i ↦ exponent P (Y i) (a' i) O) l := by
  refine iSup_le fun ν ↦ iSup_le fun hν ↦ ?_
  by_cases hi : InBudget ν
  · rw [entropy,ite_eq_left hi]
    refine rate_lower hy (fun r hr ↦ ?_)
    filter_upwards [ha,hy.eventually (open_estimate P hi ho hν (EReal.coe_lt_coe_iff.mp hr))]
      with i hi' hh
    exact hh hi'
  rw [entropy,ite_eq_right hi]
  exact bot_le

/-- The matrix half of Theorem 2.1, allowing even a varying choice
between the prescribed signs or either less restrictive option. -/
theorem variational (P : Classes ι) (hy : Tendsto Y l atTop)
    (ha : ∀ᶠ i in l, SignChoice (a' i)) :
    Bounds l (entropy P.b) (fun i ↦ exponent P (Y i) (a' i)) :=
  ⟨fun _ h ↦ open_lower P hy ha h,fun _ h ↦ closed_upper P hy a' h⟩

theorem global (P : Classes ι) (hy : Tendsto Y l atTop)
    (ha : ∀ᶠ i in l, SignChoice (a' i)) :
    Tendsto (fun i ↦ exponent P (Y i) (a' i) Set.univ) l
      (𝓝 ((2*√(∑ j, P.b j):ℝ) : EReal)) := by
  have he : entropy P.b = score P.b 0 := by
    funext ξ
    simp [score,entropy]
  have hb : 0 < ∑ j, P.b j := sum_pos (fun j _ ↦ P.pos j) univ_nonempty
  have H := variational P hy ha
  rw [he] at H
  simpa [phi_zero,mul_comm] using H.global (fun j ↦ (P.pos j).le) hb

omit [Fintype ι] [Nonempty ι] in
theorem local_mass [l.NeBot] (hy : Tendsto Y l atTop)
    (ha : ∀ᶠ i in l, SignChoice (a' i)) (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun η ↦ liminf (fun i ↦ exponent Primes.all (Y i) (a' i) (band r η)) l)
      (𝓝[>] 0) (𝓝 (envelope r : EReal)) ∧
    Tendsto (fun η ↦ limsup (fun i ↦ exponent Primes.all (Y i) (a' i) (band r η)) l)
      (𝓝[>] 0) (𝓝 (envelope r : EReal)) := by
  have h : Bounds l (entropy single) (fun i ↦ exponent Primes.all (Y i) (a' i)) :=
    variational Primes.all hy ha
  exact h.local_mass ((hy.eventually (eventually_gt_atTop 1)).mono
    fun i hi ↦ exponent_mono Primes.all hi (a' i)) hr

end
end
end ConductorCutoffs.Gram
