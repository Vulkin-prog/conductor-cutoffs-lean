module

public import ConductorCutoffs.CutProbability
public import ConductorCutoffs.ModulusProbability
public import ConductorCutoffs.EigenvectorConcentration

/-! # Prime-factor laws for moduli and for top eigenvectors -/

namespace ConductorCutoffs.Concentration
open Real Finset Filter Primes Profiles
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι α : Type*} {l : Filter α} {Y X W F G : α → ℝ} {ν : Profile ι}
    {K : Set (Profile ι)} {m : α → Set (Profile ι) → ℝ}
    {r t y c U V p a : ℝ} {b : ι → ℝ}
open FreeNumerator FreeNumerator.Conduct Tilted
variable {q : ℝ} {A : ℕ → Prop} {z : Data} {u : Region}
variable {Q : α → ℝ} {J : α → ℕ → Prop} {Z : α → Data} {T : α → Region}
variable {P : Classes ι} {B : ℝ} {M : α → ℕ → ℂ}
  {I : α → Finset ℕ} {w : α → ℕ → ℝ}

def modulusWeight (y q t : ℝ) (z : Data) (u : Region) (n : ℕ) :=
  (boundary (exp y) q z u n)^(Transition.exponent t y)

theorem weight_eq (P : Classes ι) (y q t : ℝ) (A : ℕ → Prop) (z : Data) (u : Region) :
    sampled P y (Transition.selected P y q A Set.univ) (modulusWeight y q t z u) =
      weight P y q t A z u := by
  funext K
  unfold sampled weight modulusWeight
  congr 1
  ext n
  simp only [mem_filter,Transition.mem_selected,Set.mem_univ,and_true,and_assoc]

theorem index_eq (P : Classes ι) (y : ℝ) (A : ℕ → Prop) (x : ℕ → ℂ) :
    sampled P y (Gram.restricted P y A Set.univ) (fun d ↦ ‖x d‖^2) = indexWeight P y A x := by
  funext K
  unfold sampled indexWeight Gram.energy modulus
  congr 1
  ext n
  simp only [mem_filter,Gram.mem_restricted,Set.mem_univ,and_true,and_assoc]

variable [Fintype ι] [Nonempty ι]

theorem sampled_moduli (hy : Tendsto Y l atTop) (ht : 0 ≤ t)
    (hv : ∀ᶠ i in l, Valid (Y i) (Q i) (Z i) (T i))
    (hs : Sharp l Y (fun i ↦ observed P (Y i) (Q i) t (J i) (Z i) (T i) Set.univ) (value P t)) :
    Sampled l P Y (fun i ↦ Transition.selected P (Y i) (Q i) (J i) Set.univ)
      (fun i ↦ modulusWeight (Y i) (Q i) t (Z i) (T i)) (optimum P t) := by
  constructor
  · filter_upwards [hv] with i h d _
    exact rpow_nonneg (boundary_nn (exp_pos _).le h.pos.le _ _ _) _
  simpa only [weight_eq] using moduli hy ht hv hs

theorem sampled_indices (hy : Tendsto Y l atTop) (hj : ∀ᶠ i in l, SignChoice (J i))
    (ht : ∀ᶠ i in l, Top (Gram.restricted P (Y i) (J i) Set.univ) (M i)) :
    Sampled l P Y (fun i ↦ Gram.restricted P (Y i) (J i) Set.univ)
      (fun i d ↦ ‖M i d‖^2) (optimum P 0) := by
  refine ⟨Eventually.of_forall fun _ _ _ ↦ sq_nonneg _,?_⟩
  simpa only [index_eq] using indices hy hj ht

def Law (l : Filter α) (P : Classes ι) (Y : α → ℝ) (I : α → Finset ℕ) (w : α → ℕ → ℝ) :=
  ∀ B : ℝ, 1 ≤ B → ∀ j : ι,
    InProbability l Y I w (fun i ↦ count P j B (Y i)) (share P j * ((1-1/B^2)/2)) ∧
    InProbability l Y I w (fun i ↦ logged P j B (Y i)) (share P j * (1-1/B))

theorem law_moduli (hy : Tendsto Y l atTop) (hv : ∀ᶠ i in l, Valid (Y i) (Q i) (Z i) (T i))
    (hs : Sharp l Y (fun i ↦ observed P (Y i) (Q i) 0 (J i) (Z i) (T i) Set.univ)
      (2*√(∑ j, P.b j))) :
    Law l P Y (fun i ↦ Transition.selected P (Y i) (Q i) (J i) Set.univ)
      (fun i ↦ modulusWeight (Y i) (Q i) 0 (Z i) (T i)) := by
  rw [← value_zero] at hs
  exact fun _ hB ↦ distribution (sampled_moduli hy le_rfl hv hs) hy hB

theorem law_indices (hy : Tendsto Y l atTop) (hj : ∀ᶠ i in l, SignChoice (J i))
    (ht : ∀ᶠ i in l, Top (Gram.restricted P (Y i) (J i) Set.univ) (M i)) :
    Law l P Y (fun i ↦ Gram.restricted P (Y i) (J i) Set.univ)
      (fun i d ↦ ‖M i d‖^2) :=
  fun _ hB ↦ distribution (sampled_indices hy hj ht) hy hB

end
end
end ConductorCutoffs.Concentration
