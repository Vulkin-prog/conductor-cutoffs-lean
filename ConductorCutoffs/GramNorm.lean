module

public import ConductorCutoffs.GramForm

/-! # Passage between quadratic bounds and the complex Euclidean operator norm -/

namespace ConductorCutoffs.Gram
open Real Finset Filter
open scoped Matrix.Norms.L2Operator
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open Matrix
open scoped InnerProductSpace

variable {M : ℕ} {s t : Finset ℕ} {C : ℝ}

def matrix (s : Finset ℕ) := gcdMatrix (fun d : s ↦ (d:ℕ))

def spectral (s : Finset ℕ) := ‖matrix s‖

theorem spectral_nn (s : Finset ℕ) : 0 ≤ spectral s := norm_nonneg _

def vector (s : Finset ℕ) (x : ℕ → ℝ) : EuclideanSpace ℂ s :=
  WithLp.toLp 2 (fun d ↦ (x d : ℂ))

theorem vector_sq (s : Finset ℕ) (x : ℕ → ℝ) : ‖vector s x‖^2 = energy s x := by
  rw [EuclideanSpace.norm_sq_eq,energy,Finset.sum_subtype s (p := (· ∈ s)) (F := inferInstanceAs (Fintype ↥s)) (fun _ ↦ Iff.rfl)]
  simp [vector,Complex.norm_real]

theorem inner_form (s : Finset ℕ) (x : ℕ → ℝ) :
    ⟪vector s x, toEuclideanCLM (𝕜 := ℂ) (n := ↥s) (matrix s) (vector s x)⟫_ℂ = form s x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,ofLp_toEuclideanCLM,form,bilinear,
    Finset.sum_subtype s (p := (· ∈ s)) (F := inferInstanceAs (Fintype ↥s)) (fun _ ↦ Iff.rfl)]
  simp only [dotProduct,mulVec,Complex.ofReal_sum]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_subtype s (p := (· ∈ s)) (F := inferInstanceAs (Fintype ↥s)) (fun _ ↦ Iff.rfl),sum_mul]
  refine sum_congr rfl fun e _ ↦ ?_
  simp [matrix,gcdMatrix,vector]
  ring

theorem spectral_lower (s : Finset ℕ) (x : ℕ → ℝ) :
    form s x ≤ spectral s * energy s x := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (vector s x) (toEuclideanCLM (𝕜 := ℂ) (n := ↥s) (matrix s) (vector s x))
  rw [inner_form,Complex.norm_real,Real.norm_eq_abs] at h
  refine ((le_abs_self _).trans h).trans ?_
  refine (mul_le_mul_of_nonneg_left ((toEuclideanCLM (𝕜 := ℂ) (n := ↥s) (matrix s)).le_opNorm (vector s x))
    (norm_nonneg _)).trans_eq ?_
  rw [l2_opNorm_toEuclideanCLM,spectral,← vector_sq]
  ring

def modulus {s : Finset ℕ} (x : EuclideanSpace ℂ s) (d : ℕ) : ℝ :=
  if h : d ∈ s then ‖x ⟨d,h⟩‖ else 0

theorem modulus_energy (x : EuclideanSpace ℂ s) : energy s (modulus x) = ‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,energy,Finset.sum_subtype s (p := (· ∈ s)) (F := inferInstanceAs (Fintype ↥s)) (fun _ ↦ Iff.rfl)]
  simp [modulus]

theorem modulus_bilinear (x y : EuclideanSpace ℂ s) :
    bilinear s s (modulus x) (modulus y) =
      ∑ a : s, ∑ b : s, ‖x a‖ * ‖y b‖ * gcdKernel a b := by
  unfold bilinear
  simp_rw [Finset.sum_subtype s (p := (· ∈ s)) (F := inferInstanceAs (Fintype ↥s)) (fun _ ↦ Iff.rfl)]
  simp [modulus]

theorem spectral_upper (hs : Range s M) (hc : 0 ≤ C)
    (hu : ∀ x : ℕ → ℝ, form s x ≤ C * energy s x) : spectral s ≤ C := by
  rw [spectral,← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ ?_
  let y := toEuclideanCLM (𝕜 := ℂ) (n := ↥s) (matrix s) x
  have hw : ∀ a b : s, ‖matrix s a b‖ ≤ gcdKernel a b := by
    intro a b
    simp [matrix,gcdMatrix,Complex.norm_real,abs_of_nonneg (gcdKernel_nonneg _ _)]
  have he : ‖y‖^2 ≤ bilinear s s (modulus y) (modulus x) := by
    rw [modulus_bilinear]
    exact matrix_energy hw x
  have hh (v : EuclideanSpace ℂ s) : √(form s (modulus v)) ≤ √C * ‖v‖ := by
    refine (sqrt_le_sqrt (hu (modulus v))).trans_eq ?_
    rw [modulus_energy,sqrt_mul hc,sqrt_sq (norm_nonneg _)]
  have hh' : ‖y‖^2 ≤ (√C * ‖y‖) * (√C * ‖x‖) :=
    (he.trans (cauchy hs hs _ _)).trans
      (mul_le_mul (hh _) (hh _) (sqrt_nonneg _) (by positivity))
  rw [mul_mul_mul_comm,mul_self_sqrt hc,sq,mul_left_comm C] at hh'
  rcases (norm_nonneg y).eq_or_lt with h|h
  · exact h.ge.trans (by positivity)
  exact le_of_mul_le_mul_left hh' h

theorem spectral_mono (hs : Range s M) (h : s ⊆ t) : spectral s ≤ spectral t := by
  apply spectral_upper hs (spectral_nn t)
  intro x
  let z := fun d ↦ if d ∈ s then x d else 0
  have he : energy t z = energy s x := by
    symm
    exact sum_subset_zero_on_sdiff h (fun d hd ↦ by
      simp [z,(mem_sdiff.mp hd).2]) (fun d hd ↦ by simp [z,hd])
  have hf : form s x = form t z := by
    unfold form bilinear
    apply sum_subset_zero_on_sdiff h
    · intro d hd
      simp [z,(mem_sdiff.mp hd).2]
    · intro d hd
      apply sum_subset_zero_on_sdiff h
      · intro e he
        simp [z,(mem_sdiff.mp he).2]
      · intro e he
        simp [z,hd,he]
  rw [hf,← he]
  exact spectral_lower _ _

end
end
end ConductorCutoffs.Gram
