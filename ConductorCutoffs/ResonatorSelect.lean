module

public import ConductorCutoffs.ResonatorTest

/-! # Simultaneous concentration of finitely many additive functions -/

namespace ConductorCutoffs.Resonator
open Real Finset Filter Primes
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {s a b : Finset ℕ} {m n p : ℕ} {R : ℕ → ℝ} {y z : ℝ}
variable {η B C σ θ t A D ε : ℝ}

def bad (s : Finset ℕ) (R f : ℕ → ℝ) (A : ℝ) :=
  (support s).filter (fun m ↦ mean s R f + A ≤ test f m)

def retained (s : Finset ℕ) (R : ℕ → ℝ) (T : Finset (ℕ → ℝ)) (A : ℝ) :=
  (support s).filter (fun m ↦ ∀ f ∈ T, test f m < mean s R f + A)

theorem Weights.bad_sum (h : Weights s R) {f : ℕ → ℝ} (A : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hf : ∀ p ∈ s, |f p| ≤ 1) (hr : ∀ p ∈ s, R p^2 ≤ t^2) :
    ∑ m ∈ bad s R f A, ∑ n ∈ support s, pair (coeff s R) 1 m n ≤
      exp (2*t^2*size s R+2*total s R-t*A) := by
  refine le_of_mul_le_mul_left ?_ (exp_pos (t*(mean s R f + A)))
  rw [← exp_add,show t*(mean s R f + A) + (2*t^2*size s R+2*total s R-t*A) =
    t*mean s R f+2*t^2*size s R+2*total s R by ring,mul_sum]
  refine le_trans ?_ (h.exponential ht ht' hf hr)
  refine le_trans (sum_le_sum (g := fun m ↦ ∑ n ∈ support s,
    pair (coeff s R) 1 m n * exp (t*test f m)) ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun m hm _ ↦ sum_nonneg fun n hn ↦
        mul_nonneg (h.pairs hm hn zero_le_one) (exp_pos _).le))
  intro m hm
  obtain ⟨hl,hu⟩ := mem_filter.mp hm
  rw [mul_sum]
  refine sum_le_sum fun n hn ↦ ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu ht))
    (h.pairs hl hn zero_le_one)

theorem discard {a b : Finset ℕ} (h : b ⊆ a) {x : ℕ → ℝ} (hx : ∀ m ∈ a, 0 ≤ x m) :
    Gram.form a x ≤ Gram.form b x +
      2 * ∑ m ∈ a \ b, ∑ n ∈ a, pair x 1 m n := by
  have he : ∑ m ∈ b, ∑ n ∈ a \ b, pair x 1 m n ≤
      ∑ m ∈ a \ b, ∑ n ∈ a, pair x 1 m n := by
    rw [sum_comm]
    refine sum_le_sum fun n hn ↦ ?_
    simp_rw [pair_comm x 1 _ n]
    exact sum_le_sum_of_subset_of_nonneg h fun m hm _ ↦
      pair_nn (hx _ (Finset.mem_sdiff.mp hn).1) (hx m hm) zero_le_one
  rw [← pairSum_one,← pairSum_one,pairSum,pairSum,← sum_sdiff h]
  have hb (m) : (∑ n ∈ a, pair x 1 m n) =
      (∑ n ∈ a \ b, pair x 1 m n) + ∑ n ∈ b, pair x 1 m n := (sum_sdiff h).symm
  have hu : (∑ m ∈ b, ∑ n ∈ a, pair x 1 m n) =
      (∑ m ∈ b, ∑ n ∈ a \ b, pair x 1 m n) + ∑ m ∈ b, ∑ n ∈ b, pair x 1 m n := by
    simp_rw [hb,sum_add_distrib]
  linarith

theorem union_bound {a : Finset ℕ} {α : Type*} (T : Finset α) (B : α → Finset ℕ)
    (g : ℕ → ℝ) (h : ∀ m ∈ a, ∃ f ∈ T, m ∈ B f)
    (hn : ∀ f ∈ T, ∀ m ∈ B f, 0 ≤ g m) :
    ∑ m ∈ a, g m ≤ ∑ f ∈ T, ∑ m ∈ B f, g m := by
  have hu (f) (hf : f ∈ T) :
      ∑ m ∈ a, (if m ∈ B f then g m else 0) ≤ ∑ m ∈ B f, g m := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun _ hm ↦ (mem_filter.mp hm).2)
      (fun m hm _ ↦ hn f hf m hm)
  refine le_trans ?_ (sum_le_sum hu)
  rw [sum_comm]
  refine sum_le_sum fun m hm ↦ ?_
  obtain ⟨f,hf,hb⟩ := h m hm
  rw [← sum_filter]
  exact single_le_sum (f := fun _ ↦ g m) (fun _ _ ↦ hn f hf m hb) (mem_filter.mpr ⟨hf,hb⟩)

theorem Weights.retain (h : Weights s R) (T : Finset (ℕ → ℝ)) (A : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hf : ∀ f ∈ T, ∀ p ∈ s, |f p| ≤ 1)
    (hr : ∀ p ∈ s, R p^2 ≤ t^2) :
    Gram.form (support s) (coeff s R) ≤ Gram.form (retained s R T A) (coeff s R) +
      2 * (T.card * exp (2*t^2*size s R+2*total s R-t*A)) := by
  refine (discard (filter_subset _ _) (fun _ hm ↦ h.nonneg hm)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)) _)
  let g (m) := ∑ n ∈ support s, pair (coeff s R) 1 m n
  let B (f) := bad s R f A
  refine le_trans (union_bound T B g ?_ ?_) ?_
  · intro m hm
    obtain ⟨hl,hu⟩ := Finset.mem_sdiff.mp hm
    have hh : ¬∀ f ∈ T, test f m < mean s R f+A := fun h ↦ hu (mem_filter.mpr ⟨hl,h⟩)
    push Not at hh
    obtain ⟨f,hf,hg⟩ := hh
    exact ⟨f,hf,mem_filter.mpr ⟨hl,hg⟩⟩
  · intro _ _ m hm
    exact sum_nonneg fun _ hn ↦ h.pairs (mem_filter.mp hm).1 hn zero_le_one
  · rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun f hT ↦ h.bad_sum A ht ht' (hf f hT) hr

end
end
end ConductorCutoffs.Resonator
