module

public import ConductorCutoffs.TransitionHolder

/-! # A fixed collection of dual tests controls every permitted modulus -/

namespace ConductorCutoffs.Transition
open Real Finset Filter FreeNumerator FreeNumerator.Conduct Primes Profiles
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] (P : Classes ι) {y Q t p ε δ R : ℝ} {T : Finset ℕ}
    {z : Data} {u : Region}

open Tilted

theorem mass_upper {ν : Profile ι} {C : ℝ} (h : InBudget ν C) : mass ν ≤ C := by
  refine le_trans ?_ h.2
  unfold mass first
  refine sum_le_sum fun i _ ↦ ?_
  rw [MeasureTheory.measureReal_def,← MeasureTheory.FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]
  exact mass_le_moment (h.1 i)

def full (Q : ℝ) := (box Q).filter P.admissible

def selected (y Q : ℝ) (A : ℕ → Prop) (F : Set (Profile ι)) :=
  (full P Q).filter (fun q ↦ A q ∧ emp P y q ∈ F)

variable {P} {q : ℕ} {A : ℕ → Prop} {F : Set (Profile ι)}

omit [Fintype ι] in
theorem mem_selected :
    q ∈ selected P y Q A F ↔ (q ∈ box Q ∧ P.admissible q) ∧ A q ∧ emp P y q ∈ F := by
  simp only [selected,full,mem_filter]

theorem selected_budget (hy : 1 < y) (hq : 0 < Q) (hu : Q ≤ (exp y)^3)
    (h : q ∈ selected P y Q A F) : InBudget (emp P y q) 4 := by
  obtain ⟨⟨hc,ha⟩,_⟩ := mem_selected.mp h
  exact wide_budget P (pos_box hc) ha hy ((le_box hq.le hc).trans (by linarith))

variable (P)

def adjusted (t δ y : ℝ) (Z : ℕ → ℝ) (q : ℕ) :=
  exp (-(1-δ)*t*S y*mass (emp P y q)) * (Z q)^2

def contribution (t δ ε R y : ℝ) (Z : ℕ → ℝ) (W : Trial ι) (q : ℕ) :=
  exp ((R+4*t*δ+ε-(W.z+I P.b W + ε))*S y) *
    (exp (-S y * pairing (emp P y q) W) * (Z q)^2)

theorem majorize (ht : 0 ≤ t) (hd : 0 ≤ δ) (hy : 1 < y) (h : InBudget (emp P y q) 4)
    {W : Trial ι} (hw : objective P.b (emp P y q) W - t*mass (emp P y q) < R)
    (ε : ℝ) (Z : ℕ → ℝ) :
    adjusted P t δ y Z q ≤ contribution P t δ ε R y Z W q := by
  have hh := mul_le_mul_of_nonneg_left (mass_upper h) (mul_nonneg ht hd)
  unfold objective at hw
  rw [adjusted,contribution,← mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [exp_le_exp]
  linarith only [mul_lt_mul_of_pos_right hw (S_pos hy),mul_le_mul_of_nonneg_right hh (S_pos hy).le]

theorem finite_sum (ht : 0 ≤ t) (hd : 0 ≤ δ) (he : 0 < ε) (R : ℝ)
    (U : Finset (Trial ι)) :
    ∀ᶠ y : ℝ in atTop, ∀ {Q : ℝ}, 1 ≤ Q → Q ≤ (exp y)^3 →
      ∀ {z : Data} {u : Region}, z.Ok (exp y) ((exp y)^2) Q → u.Ok (exp y) ((exp y)^2) Q →
      ∀ {T : Finset ℕ}, T ⊆ full P Q → (∀ q ∈ T, InBudget (emp P y q) 4) →
      (∀ q ∈ T, ∃ W ∈ U, objective P.b (emp P y q) W - t*mass (emp P y q) < R) →
        ∑ q ∈ T, adjusted P t δ y (boundary (exp y) Q z u) q ≤
          U.card * (Q * exp ((R+4*t*δ+ε)*S y)) := by
  have hall : ∀ᶠ y : ℝ in atTop, ∀ W ∈ U, ∀ {Q : ℝ}, 1 ≤ Q → Q ≤ (exp y)^3 →
      ∀ {z : Data} {u : Region}, z.Ok (exp y) ((exp y)^2) Q → u.Ok (exp y) ((exp y)^2) Q →
        ∑ q ∈ full P Q, exp (-S y * pairing (emp P y q) W) * boundary (exp y) Q z u q ^ 2 ≤
          Q * exp ((W.z+I P.b W+ε)*S y) :=
    (eventually_all_finset U).mpr (fun W _ ↦ mgf P W he)
  filter_upwards [hall,eventually_gt_atTop 1] with y H hy Q hq hu z u hz hl T hT hb hw
  let Z := boundary (exp y) Q z u
  let g := contribution P t δ ε R y Z
  have hn : ∀ W q, 0 ≤ g W q := fun W q ↦ by unfold g contribution; positivity
  calc
    _ ≤ ∑ q ∈ T, ∑ W ∈ U, g W q := by
      refine sum_le_sum fun q h ↦ ?_
      obtain ⟨W,ha,hh⟩ := hw q h
      exact (majorize P ht hd hy (hb q h) hh ε Z).trans
        (single_le_sum (f := fun W ↦ g W q) (fun W _ ↦ hn W q) ha)
    _ ≤ _ := by
      rw [sum_comm,← nsmul_eq_mul,← sum_const]
      refine sum_le_sum fun W hW ↦ ?_
      refine le_trans (sum_le_sum_of_subset_of_nonneg hT (fun q _ _ ↦ hn W q)) ?_
      unfold g contribution
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (H W hW hq hu hz hl) (exp_pos _).le).trans_eq ?_
      rw [mul_left_comm,← exp_add]
      ring_nf

end
end
end ConductorCutoffs.Transition
