module

public import ConductorCutoffs.Concentration

/-! # Finite concentration inequality for complex eigenvectors of GCD matrices -/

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

def modulus (x : ℕ → ℂ) (d : ℕ) := ‖x d‖

structure Top (s : Finset ℕ) (x : ℕ → ℂ) : Prop where
  unit : energy s (modulus x) = 1
  eigen : ∀ d ∈ s, (spectral s : ℂ)*x d =
    ∑ e ∈ s, (gcdKernel d e:ℂ)*x e

theorem Top.row (h : Top s x) (hd : d ∈ s) :
    spectral s * modulus x d ≤ ∑ e ∈ s, gcdKernel d e * modulus x e := by
  have he := norm_sum_le s (fun e ↦ (gcdKernel d e:ℂ)*x e)
  rw [← h.eigen d hd] at he
  simpa only [modulus,norm_mul,Complex.norm_real,Real.norm_of_nonneg (spectral_nn s),
    Real.norm_of_nonneg (gcdKernel_nonneg _ _)] using he

theorem Top.pair (h : Top s x) (hu : u ⊆ s) :
    spectral s * energy u (modulus x) ≤ bilinear u s (modulus x) (modulus x) := by
  rw [energy,bilinear,mul_sum]
  refine sum_le_sum fun d hd ↦ ?_
  rw [sq,mul_comm _ (modulus x d * _),mul_assoc,mul_comm (modulus x d) (spectral s)]
  refine (mul_le_mul_of_nonneg_left (h.row (hu hd)) (norm_nonneg _)).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ by unfold modulus;ring

theorem Top.estimate (h : Top s x) (hs : Gram.Range s M) (hu : u ⊆ s) :
    spectral s * energy u (modulus x) ≤ spectral u := by
  let e := energy u (modulus x)
  have he : 0 ≤ e := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hn := mul_nonneg (spectral_nn s) he
  rcases hn.eq_or_lt with hz|hp
  · exact hz.ge.trans (spectral_nn _)
  have hh := pow_le_pow_left₀ hn ((h.pair hu).trans
    (Gram.cauchy (hs.subset hu) hs _ _)) 2
  rw [mul_pow (√_),sq_sqrt (form_nn (hs.subset hu) _),sq_sqrt (form_nn hs _)] at hh
  have hh' := mul_le_mul (spectral_lower u (modulus x)) (spectral_lower s (modulus x))
    (form_nn hs _) (mul_nonneg (spectral_nn _) he)
  rw [h.unit,mul_one] at hh'
  refine le_of_mul_le_mul_right ?_ hp
  rw [← sq]
  exact hh.trans (hh'.trans_eq (by unfold e;ring))

theorem Top.fraction (h : Top s x) (hs : Gram.Range s M) (hu : u ⊆ s) (hp : 0 < spectral s) :
    energy u (modulus x) ≤ spectral u / spectral s :=
  (le_div_iff₀ hp).mpr (by rw [mul_comm];exact h.estimate hs hu)

end
end
end ConductorCutoffs.Concentration
