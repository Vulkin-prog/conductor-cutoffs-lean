module

public import ConductorCutoffs.DyadicBlocks

/-! # The unnormalized bilinear blocks on a collection of rectangles

Multiplying by the modulus removes the Fourier normalization. The
first transform has the negative sign. The second transform includes
the cutoff difference, which can depend on the reduced denominator.
-/

namespace ConductorCutoffs.Proj
open Finset FreeNumerator FreeNumerator.Conduct PrimeVariance
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {Q R Y F D : ℝ} {q k d c : ℕ} {κ : Type*}

def symbol (q c : ℕ) (F D : ℝ) (d : ℕ) (β : ℕ → ℂ) (I : Finset ℕ) (χ : DC q) :=
  sign F D χ.conductor d * conj (χ c) * twistI β I χ

def V (q c : ℕ) (F D R : ℝ) (β : ℕ → ℂ) (I : Finset ℕ) (k : ℕ) :=
  project (pool (box R) q) (symbol q c F D (denom q k) β I) k

def U (q : ℕ) (α : ℕ → ℂ) (J : Finset ℕ) (k : ℕ) :=
  Grids.transform α J ((k:ℝ)/q)

theorem V_eq (q c : ℕ) (F D R : ℝ) (β : ℕ → ℂ) (I : Finset ℕ) (k : ℕ) :
    V q c F D R β I k =
      ∑ n ∈ I, β n * ∑ χ ∈ pool (box R) q, coeff q c F D n k χ := by
  simp only [V,project,symbol,twistI,coeff,zeta,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem U_eq (q : ℕ) (α : ℕ → ℂ) (J : Finset ℕ) (k : ℕ) :
    U q α J k = ∑ m ∈ J, α m * conj (ray q k m) := by
  simp only [U,Grids.transform,ray,phase_agrees,PrimeVariance.phase_neg]

def piece (q c : ℕ) (F D R Y : ℝ) (α β : ℕ → ℂ) (I J : Finset ℕ) :=
  rectangle β I J (fun m n ↦ α m * element q c F D R Y m n)

theorem piece_eq (q c : ℕ) (F D R Y : ℝ) (α β : ℕ → ℂ) (I J : Finset ℕ) :
    piece q c F D R Y α β I J =
      ∑ k ∈ keys Y q, U q α J k * V q c F D R β I k := by
  simp only [piece,rectangle,element,mul_sum]
  have flip (S : Finset ℕ) (g : ℕ → ℕ → ℂ) :
      ∑ i ∈ S, ∑ k ∈ keys Y q, g i k = ∑ k ∈ keys Y q, ∑ i ∈ S, g i k := sum_comm
  simp_rw [flip J,flip I]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [U_eq,V_eq,mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun _ _ ↦ ?_
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

def block (q c : ℕ) (F D R Y : ℝ) (α β : ℕ → ℂ) (T : Finset κ)
    (I J : κ → Finset ℕ) :=
  ∑ i ∈ T, piece q c F D R Y α β (I i) (J i)

theorem block_zero [NeZero q] (hr : 0 < R) (hy : 0 < Y) (h : ¬valid F D R Y)
    (c : ℕ) (α β : ℕ → ℂ) (T : Finset κ) (I J : κ → Finset ℕ) :
    block q c F D R Y α β T I J = 0 := by
  simp [block,piece,rectangle,element_zero hr hy h]

theorem block_eq (q c : ℕ) (F D R Y : ℝ) (α β : ℕ → ℂ) (T : Finset κ)
    (I J : κ → Finset ℕ) :
    block q c F D R Y α β T I J =
      ∑ k ∈ keys Y q, ∑ i ∈ T, U q α (J i) k * V q c F D R β (I i) k := by
  simp only [block,piece_eq]
  rw [sum_comm]

def kernelQ (q c : ℕ) (F D : ℝ) (m n : ℕ) :=
  chiDelta F q c (m*n) - upper D q c m n

def rectangles (q c : ℕ) (F D : ℝ) (α β : ℕ → ℂ) (T : Finset κ)
    (I J : κ → Finset ℕ) :=
  ∑ i ∈ T, rectangle β (I i) (J i) (fun m n ↦ α m * kernelQ q c F D m n)

theorem reconstruct [NeZero q] (hq : (q:ℝ) ≤ 2*Q) (hc : c.Coprime q)
    (F D : ℝ) (α β : ℕ → ℂ) (T : Finset κ) (I J : κ → Finset ℕ) :
    (q:ℂ) * rectangles q c F D α β T I J =
      ∑ R ∈ bands Q, ∑ Y ∈ bands Q, block q c F D R Y α β T I J := by
  have he (m n : ℕ) : (q:ℂ) * kernelQ q c F D m n =
      ∑ R ∈ bands Q, ∑ Y ∈ bands Q, element q c F D R Y m n :=
    (partition hq hc F D m n).symm
  have finish (g : κ → ℝ → ℂ) :
      ∑ i ∈ T, ∑ R ∈ bands Q, g i R = ∑ R ∈ bands Q, ∑ i ∈ T, g i R := sum_comm
  have flip (S : Finset ℕ) (g : ℕ → ℝ → ℂ) :
      ∑ i ∈ S, ∑ R ∈ bands Q, g i R = ∑ R ∈ bands Q, ∑ i ∈ S, g i R := sum_comm
  simp only [rectangles,block,piece,rectangle,mul_sum]
  have hh (m n : ℕ) : (q:ℂ) * (β n * (α m * kernelQ q c F D m n)) =
      ∑ R ∈ bands Q, ∑ Y ∈ bands Q, β n * (α m * element q c F D R Y m n) := by
    rw [mul_left_comm,mul_left_comm (q:ℂ),he]
    simp only [mul_sum]
  simp_rw [hh]
  simp only [flip,finish]

end
end
end ConductorCutoffs.Proj
