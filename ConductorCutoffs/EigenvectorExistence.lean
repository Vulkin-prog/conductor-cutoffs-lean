module

public import ConductorCutoffs.EigenvectorBounds
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Existence of a top eigenvector on every nonempty set of indices -/

namespace ConductorCutoffs.Concentration
open Real Finset Filter Primes Profiles
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι α : Type*} {l : Filter α} {Y X W F G : α → ℝ} {ν : Profile ι}
    {K : Set (Profile ι)} {m : α → Set (Profile ι) → ℝ}
    {r t y c U V p a : ℝ} {b : ι → ℝ}
variable {M d : ℕ} {s u : Finset ℕ} {x : ℕ → ℂ}
open Gram

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

theorem positive (hs : Gram.Range s M) : (matrix s).PosSemidef := by
  let B : Matrix ↥(Ioc 0 M) ↥s ℂ := Matrix.of fun j d ↦ (entry j d : ℂ)
  have he : matrix s = Bᴴ * B := by
    ext d e
    change (gcdKernel d e:ℂ) = _
    rw [← entry_mul (hs d d.property).1 (hs d d.property).2 e,
      Finset.sum_subtype (Ioc 0 M) (p := (· ∈ Ioc 0 M))
        (F := inferInstanceAs (Fintype ↥(Ioc 0 M))) (fun _ ↦ Iff.rfl)]
    simp [B,Matrix.mul_apply]
  rw [he]
  exact posSemidef_conjTranspose_mul_self B

theorem exists_top (hs : Gram.Range s M) (hne : s.Nonempty) : ∃ x, Top s x := by
  let : Nonempty ↥s := hne.to_subtype
  have hp := positive hs
  have hh := hp.isHermitian
  have he := CStarAlgebra.norm_mem_spectrum_of_nonneg (matrix s) (nonneg_iff_posSemidef.mpr hp)
  rw [hh.spectrum_real_eq_range_eigenvalues] at he
  obtain ⟨i,hi⟩ := he
  let z := hh.eigenvectorBasis i
  let x (d : ℕ) := if h : d ∈ s then z ⟨d,h⟩ else 0
  have hx : modulus x = Gram.modulus z := by
    funext d
    by_cases h : d ∈ s <;> simp [x,modulus,Gram.modulus,h]
  refine ⟨x,?_,?_⟩
  · rw [hx,modulus_energy]
    simp [z]
  intro d hd
  have ht := congrFun (hh.mulVec_eigenvectorBasis i) ⟨d,hd⟩
  rw [hi,Pi.smul_apply,Complex.real_smul] at ht
  rw [Finset.sum_subtype s (p := (· ∈ s)) (F := inferInstanceAs (Fintype ↥s)) (fun _ ↦ Iff.rfl)]
  simpa [spectral,mulVec,dotProduct,matrix,gcdMatrix,x,hd,z] using ht.symm

end
end
end ConductorCutoffs.Concentration
