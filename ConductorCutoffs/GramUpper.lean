module

public import ConductorCutoffs.GramPartition
public import ConductorCutoffs.GramNorm
public import ConductorCutoffs.GramLocal
public import ConductorCutoffs.LogRate

/-! # Closed-set upper bound of Theorem 2.1 for the GCD matrix -/

namespace ConductorCutoffs.Gram
open Real Finset Filter
open scoped Matrix.Norms.L2Operator
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Primes Profiles Euler FreeNumerator
variable {ι : Type*} [Fintype ι] (P : Classes ι) {s t : Finset ℕ} {d : ℕ} {y R ε : ℝ}

def restricted (y : ℝ) (A : ℕ → Prop) (F : Set (Profile ι)) :=
  (upto (exp y)).filter (fun d : ℕ ↦ exp y / 2 < d ∧ P.admissible d ∧ A d ∧ emp P y d ∈ F)

def exponent (y : ℝ) (A : ℕ → Prop) (F : Set (Profile ι)) :=
  logRate y (spectral (restricted P y A F))

variable {P} {A : ℕ → Prop} {F : Set (Profile ι)}

omit [Fintype ι] in
theorem mem_restricted : d ∈ restricted P y A F ↔ (d:ℝ) ≤ exp y ∧
    exp y/2 < d ∧ P.admissible d ∧ A d ∧ emp P y d ∈ F := by
  rw [restricted,mem_filter,upto,mem_Ioc,Nat.le_floor_iff (exp_pos y).le]
  exact ⟨fun h ↦ ⟨h.1.2,h.2⟩,fun h ↦ ⟨⟨by
    exact_mod_cast (show (0:ℝ) < d from lt_trans (by positivity) h.2.1),h.1⟩,h.2⟩⟩

omit [Fintype ι] in
theorem allowed (P : Classes ι) (y : ℝ) (A : ℕ → Prop) (F : Set (Profile ι)) :
    Allowed P y (restricted P y A F) :=
  ⟨fun _ h ↦ mem_Ioc.mp (mem_filter.mp h).1,fun _ h ↦ (mem_restricted.mp h).2.2.1⟩

omit [Fintype ι] in
theorem exponent_mono (P : Classes ι) (hy : 1 < y) (A : ℕ → Prop) :
    Monotone (exponent P y A) := by
  intro F G h
  refine rate_mono hy (spectral_mono (allowed P y A F).range fun d hd ↦ ?_)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := mem_restricted.mp hd
  exact mem_restricted.mpr ⟨h₁,h₂,h₃,h₄,h h₅⟩

variable (P)

theorem finite_upper (T : Finset (Trial ι)) (r : ℝ) (hr : r < R) :
    ∀ᶠ y : ℝ in atTop, ∀ {s : Finset ℕ}, Allowed P y s →
      (∀ d ∈ s, ∃ W ∈ T, objective P.b (emp P y d) W < r) → spectral s ≤ exp (R*S y) := by
  let δ := (R-r)/3
  have he : 0 < δ := by unfold δ; linarith
  have hu : ∀ᶠ y : ℝ in atTop, ∀ W ∈ T, ∀ {t : Finset ℕ}, Allowed P y t →
      (∀ d ∈ t, objective P.b (emp P y d) W < r) →
        ∀ x : ℕ → ℝ, form t x ≤ exp ((r+2*δ)*S y) * energy t x :=
    (eventually_all_finset T).mpr (fun W _ ↦ local_form P W r he)
  filter_upwards [hu,absorb T.card (show r+2*δ < R by unfold δ; linarith)]
    with y hy ht s hs hg
  have : Nonempty (Trial ι) := ⟨⟨1,one_pos,fun _ ↦ tilt (le_refl 1) 1⟩⟩
  choose! g h₁ h₂ using hg
  refine spectral_upper hs.range (exp_pos _).le fun x ↦ ?_
  refine le_trans (partition_upper hs.range h₁ x ?_) (mul_le_mul_of_nonneg_right ht (energy_nn s x))
  intro W hW
  refine hy W hW (hs.subset (filter_subset _ s)) (fun d hd ↦ ?_) x
  obtain ⟨hd,h⟩ := mem_filter.mp hd
  exact h ▸ h₂ d hd

/-- Only the upper cutoff on indices is needed. The subset may vary arbitrarily with y. -/
theorem closed_estimate (hF : IsClosed F) (hr : (⨆ ν ∈ F, entropy P.b ν) < R) :
    ∀ᶠ y : ℝ in atTop, ∀ {s : Finset ℕ}, Allowed P y s →
      (∀ d ∈ s, emp P y d ∈ F) → spectral s ≤ exp (R*S y) := by
  obtain ⟨r,h₁,h₂⟩ := EReal.exists_between_coe_real hr
  have h : ∀ ν ∈ {ν : Profile ι | InBudget ν} ∩ F, score P.b 0 ν < r := by
    intro ν hν
    have hu : entropy P.b ν < r := (show entropy P.b ν ≤ ⨆ ξ ∈ F, entropy P.b ξ from
      le_iSup_of_le ν (le_iSup_of_le hν.2 le_rfl)).trans_lt h₁
    simpa [score,entropy] using hu
  obtain ⟨T,ht⟩ := finite_trials (fun j ↦ (P.pos j).le) ((compact_budget 1).inter_right hF) h
  filter_upwards [finite_upper P T r (EReal.coe_lt_coe_iff.mp h₂),eventually_gt_atTop 1]
    with y hu hy s hs hg
  refine hu hs fun d hd ↦ ?_
  simpa only [zero_mul,sub_zero] using ht _ ⟨hs.budget hy hd,hg d hd⟩

/-- Equation (upper-set) with arbitrary further restrictions, including both Möbius signs. -/
theorem closed_upper {α : Type*} {l : Filter α} {Y : α → ℝ} (hy : Tendsto Y l atTop)
    (A : α → ℕ → Prop) (hF : IsClosed F) :
    limsup (fun i ↦ exponent P (Y i) (A i) F) l ≤ ⨆ ν ∈ F, entropy P.b ν := by
  refine rate_upper hy (fun R hR ↦ ?_)
  filter_upwards [hy.eventually (closed_estimate P hF hR)] with i hi
  exact hi (allowed P (Y i) (A i) F) fun _ hd ↦ (mem_restricted.mp hd).2.2.2.2

end
end
end ConductorCutoffs.Gram
