module

public import ConductorCutoffs.IncidenceTransfer
public import ConductorCutoffs.RegionMean

/-! # Reconstructing restricted blocks on moving rectangles -/

namespace ConductorCutoffs.Restricted
open Finset FreeNumerator FreeNumerator.Conduct Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Proj

variable {X Z M N F D R Y Q : ℝ} {q : ℕ} {A : Set ℕ}
    {κ : Type*} {T : Finset κ} {I J : ℕ → κ → Finset ℕ}
    {z : Data} {u : Region}

theorem Tsum_univ [NeZero q] (hc : (z.c q).Coprime q) (u : Region) (F D : ℝ) :
    Tsum Set.univ z u F D q = discrepancy z u F D q := by
  rw [Tsum,Layers.difference,div_eq_iff (by exact_mod_cast NeZero.ne q : (q:ℂ) ≠ 0)]
  simp only [domain,unfiltered hc,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- Linear evaluation of any unnormalized kernel on a rectangle layer. -/
def applyLayer (α β : ℕ → ℂ) (T : Finset κ) (I J : κ → Finset ℕ) (g : ℕ → ℕ → ℂ) :=
  ∑ i ∈ T, rectangle β (I i) (J i) (fun m n ↦ α m * g m n)

theorem layer_sum {ι : Type*} (S : Finset ι) (α β : ℕ → ℂ) (T : Finset κ)
    (I J : κ → Finset ℕ) (g : ι → ℕ → ℕ → ℂ) :
    applyLayer α β T I J (fun m n ↦ ∑ i ∈ S, g i m n) =
      ∑ i ∈ S, applyLayer α β T I J (g i) := by
  simp only [applyLayer,rectangle,mul_sum]
  have h (i : κ) (n : ℕ) :
      ∑ m ∈ J i, ∑ j ∈ S, β n * (α m * g j m n) =
      ∑ j ∈ S, ∑ m ∈ J i, β n * (α m * g j m n) := sum_comm
  simp_rw [h]
  rw [sum_comm (s := S)]
  exact sum_congr rfl fun _ _ ↦ sum_comm

def layer (A : Set ℕ) (z : Data) (F D : ℝ) (T : Finset κ) (I J : ℕ → κ → Finset ℕ) (q : ℕ) :=
  applyLayer (z.α q) z.β T (I q) (J q) (numerator A q (z.c q) F D)

def familyAt (A : Set ℕ) (z : Data) (F D R Y : ℝ) (T : Finset κ)
    (I J : ℕ → κ → Finset ℕ) (q : ℕ) :=
  blockSum A q (z.c q) F D R Y (z.α q) z.β T (I q) (J q)

theorem part_form (A : Set ℕ) (z : Data) (F D R Y : ℝ) (T : Finset κ)
    (I J : ℕ → κ → Finset ℕ) (q : ℕ) :
    applyLayer (z.α q) z.β T (I q) (J q) (part A q (z.c q) F D R Y) =
      familyAt A z F D R Y T I J q := by
  unfold part familyAt blockSum
  rw [layer_sum]
  exact sum_congr rfl fun _ _ ↦ layer_sum ..

theorem reconstruct (hq : (q:ℝ) ≤ 2*Q) (A : Set ℕ) (z : Data) (F D : ℝ)
    (T : Finset κ) (I J : ℕ → κ → Finset ℕ) :
    layer A z F D T I J q = ∑ R ∈ bands Q, ∑ Y ∈ bands Q, familyAt A z F D R Y T I J q := by
  have hh : numerator A q (z.c q) F D = (fun m n ↦
      ∑ R ∈ bands Q, ∑ Y ∈ bands Q, part A q (z.c q) F D R Y m n) :=
    funext fun _ ↦ funext fun _ ↦ split_numerator hq ..
  rw [layer,hh,layer_sum]
  refine sum_congr rfl fun R _ ↦ ?_
  rw [layer_sum]
  exact sum_congr rfl fun _ _ ↦ part_form ..

theorem invalid (hr : 0 < R) (hy : 0 < Y) (hv : ¬ valid F D R Y)
    (A : Set ℕ) (z : Data) (Q : ℝ) (w : ℕ → ℝ)
    (T : Finset κ) (I J : ℕ → κ → Finset ℕ) :
    squareSum Q w (familyAt A z F D R Y T I J) = 0 := by
  refine sum_eq_zero fun q hq ↦ ?_
  let : NeZero q := ⟨(pos_box hq).ne'⟩
  rw [← part_form]
  simp [applyLayer,rectangle,part_zero hr hy hv]

end
end
end ConductorCutoffs.Restricted
