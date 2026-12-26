module

public import ConductorCutoffs.Cover
public import ConductorCutoffs.CommonGrid

/-! # Lemma 4.1 without the logarithmic loss -/

namespace ConductorCutoffs.Grids
open Finset FreeNumerator Real

@[expose] public section
noncomputable section

variable {M Y ε : ℝ} {a l q : ℕ} {κ : Type*} {T : Finset κ}
    {J : κ → Finset ℕ} {α : ℕ → ℂ}

def A (q : ℕ) (Y : ℝ) (W : ℕ → ℝ) (α : ℕ → ℂ) (T : Finset κ) (J : κ → Finset ℕ) :=
  ∑ d ∈ q.divisors with d ∈ box Y, (W (q/d))⁻¹ * block α T J d

def slice (Y : ℝ) (α : ℕ → ℂ) (T : Finset κ) (J : κ → Finset ℕ) (d : ℕ) :=
  if d ∈ box Y then block α T J d else 0

theorem slice_nn (Y : ℝ) (α : ℕ → ℂ) (T : Finset κ) (J : κ → Finset ℕ) (d : ℕ) :
    0 ≤ slice Y α T J d := ite_nonneg (block_nn ..) le_rfl

theorem A_eq (q : ℕ) (Y : ℝ) (a : ℕ) (α : ℕ → ℂ) (T : Finset κ) (J : κ → Finset ℕ) :
    A q Y (fun s ↦ divisorCount s ^ a) α T J = load (slice Y α T J) a q := by
  simp only [A,load,discount,slice,sum_filter,mul_ite,mul_zero,mul_comm]

theorem slice_grid (h : Chunks M α T J) (hl : 0 < l) (Y : ℝ) :
    ∑ d ∈ l.divisors, slice Y α T J d ≤ (56*M+4*l)*M := by
  refine le_trans (sum_le_sum fun d _ ↦ ?_) (grid h hl)
  unfold slice
  split
  · exact le_rfl
  · exact block_nn ..

theorem parseval (h : Chunks M α T J) (hy : 0 ≤ Y) (q : ℕ) :
    A q Y (fun _ ↦ 1) α T J ≤ divisorCount q * ((56*M+8*Y)*M) := by
  have hm := h.size
  rw [A,divisorCount,← nsmul_eq_mul,← sum_const]
  rw [sum_filter]
  refine sum_le_sum fun d hd ↦ ?_
  split
  next hdy =>
    rw [inv_one,one_mul]
    have hp := Nat.pos_of_mem_divisors hd
    exact (single_le_sum (fun n _ ↦ block_nn α T J n)
      (Nat.mem_divisors.mpr ⟨dvd_refl d,hp.ne'⟩)).trans
        ((grid h hp).trans (mul_le_mul_of_nonneg_right (by linarith [le_box hy hdy])
          (by linarith)))
  next => positivity

/-- Strengthening of Lemma 4.1. No logarithmic factor in q is needed.
The coefficient sets may be arbitrary pairwise disjoint subsets. -/
theorem grid_cover (h : Chunks M α T J) (hq : 0 < q) (hy : 0 ≤ Y)
    (hε : 0 ≤ ε) (ha : 2 ≤ a) (hx : 1 ≤ 2^a * ε) :
    A q Y (fun s ↦ divisorCount s ^ a) α T J ≤
      (56*M + 8*Y*(q:ℝ)^ε)*M := by
  have hm := h.size
  rw [A_eq]
  by_cases hu : 1 ≤ 2*Y
  · refine cover_bound hq hε ha hx hu (fun _ _ ↦ slice_nn ..) ?_ ?_
    · intro d _ hd
      exact le_box hy (by by_contra hn; simp [slice,hn] at hd)
    · intro l hl hh
      refine (slice_grid h (Nat.pos_of_mem_divisors hl) Y).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · have he (d : ℕ) (hd : d ∈ q.divisors) : d ∉ box Y := fun he ↦ hu
      ((Nat.one_le_cast.mpr (Nat.pos_of_mem_divisors hd)).trans (le_box hy he))
    have hz : load (slice Y α T J) a q = 0 := by
      exact sum_eq_zero fun d hd ↦ by simp [slice,he d hd]
    rw [hz]
    positivity

/-- The ceiling chosen in the paper with a uniform absolute constant. -/
theorem lemma_grids (h : Chunks M α T J) (hq : 0 < q) (hy : 0 ≤ Y)
    (hε : 0 < ε) (he : ε < 1) :
    A q Y (fun s ↦ divisorCount s ^ ⌈4/ε⌉₊) α T J ≤
      56*M*(M+Y*(q:ℝ)^ε) := by
  have hm := h.size
  obtain ⟨ha,hx⟩ := ceiling_ok hε he
  refine (grid_cover h hq hy hε.le ha hx).trans ?_
  have hnn : 0 ≤ M*Y*(q:ℝ)^ε := by positivity
  linarith

end
end
end ConductorCutoffs.Grids
