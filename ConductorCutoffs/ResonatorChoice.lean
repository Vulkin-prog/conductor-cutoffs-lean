module

public import ConductorCutoffs.ResonatorClean

/-! # A finite witness for all inequalities in the selection lemma -/

namespace ConductorCutoffs.Resonator
open Real Finset Filter Primes
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {s a b : Finset ℕ} {m n p : ℕ} {R : ℕ → ℝ} {y z : ℝ}
variable {η B C σ θ t A D ε : ℝ}
variable {ι : Type*} {P : Classes ι}
variable {F K L h c δ : ℝ} {T : Finset (ℕ → ℝ)}

/-- The nonzero support and the scale of the selected coefficients.
The sum constraints are all imposed on this same support. -/
structure Chosen (P : Classes ι) (y B θ σ η A h c K D : ℝ)
    (a : Finset ℕ) (x : ℕ → ℝ) : Prop where
  ne : a.Nonempty
  slice : Slice a D
  upper : ∀ n ∈ a, (n:ℝ) ≤ exp (θ*y)
  sf : ∀ n ∈ a, Squarefree n
  admissible : ∀ n ∈ a, P.admissible n
  factors : ∀ n ∈ a, ∀ p ∈ n.primeFactors, y < p ∧ (p:ℝ) ≤ y^B
  pos : ∀ n ∈ a, 0 < x n
  norm : Gram.energy a x ≤ 1
  peak : ∀ n ∈ a, x n ^ 2 ≤ exp (A*y) / D
  absolute : pairSum a x 2 ≤ exp (K*S y)
  distant : remote a x y σ ≤ exp (-c*y)
  keep : exp (h*S y) ≤ close a x y σ η

variable {x : ℕ → ℝ}

theorem Chosen.D_upper (H : Chosen P y B θ σ η A h c K D a x) : D ≤ exp (θ*y) := by
  obtain ⟨n,hn⟩ := H.ne
  exact (H.slice.range n hn).1.trans (H.upper n hn)

theorem Chosen.positive (H : Chosen P y B θ σ η A h c K D a x) (hn : n ∈ a) :
    0 < n :=
  Nat.pos_of_ne_zero (H.sf n hn).ne_zero

theorem Chosen.full (H : Chosen P y B θ σ η A h c K D a x) :
    exp (h*S y) ≤ Gram.form a x := by
  rw [← pairSum_one]
  refine H.keep.trans (sum_le_sum fun m hm ↦ ?_)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun n hn _ ↦ pair_nn (H.pos m hm).le (H.pos n hn).le zero_le_one)

theorem Data.absolute (H : Data P y B C K L s R) (ha : a ⊆ support s) :
    pairSum a (coeff s R) 2 ≤ exp (2*K*S y) := by
  have ht := H.upper (by norm_num : (0:ℝ) ≤ 2)
  rw [mul_assoc]
  refine le_trans ?_ (ht.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left H.total_upper (by norm_num))))
  unfold pairSum
  refine le_trans (sum_le_sum (g := fun m ↦ ∑ n ∈ support s, pair (coeff s R) 2 m n) ?_)
    (sum_le_sum_of_subset_of_nonneg ha (fun _ hm _ ↦ sum_nonneg fun _ hn ↦
      H.pairs hm hn (by norm_num)))
  exact fun _ hm ↦ sum_le_sum_of_subset_of_nonneg ha
    (fun _ hn _ ↦ H.pairs (ha hm) hn (by norm_num))

def saving (B σ : ℝ) := σ*(1/(4*B))/2

theorem saving_pos (hb : 0 < B) (hs : 0 < σ) : 0 < saving B σ := by
  unfold saving
  positivity

theorem distant_bound (P : Classes ι) (hb : 0 < B) (hs : 0 < σ) (hk : 0 < K) :
    ∀ᶠ y : ℝ in atTop, ∀ {s a : Finset ℕ} {R : ℕ → ℝ} {C L : ℝ},
      Data P y B C K L s R → a ⊆ support s →
      remote a (coeff s R) y σ ≤ exp (-saving B σ*y) := by
  filter_upwards [remote_cost hk (saving_pos hb hs),eventually_gt_atTop 1]
    with y hh hy s a R C L H ha
  have hp := zero_lt_one.trans hy
  refine (H.remote_main ha hy hb H.high σ).trans (exp_le_exp.mpr ?_)
  have ht := (mul_le_mul_of_nonneg_left H.total_upper
    (show 0 ≤ 2*y^(1/4:ℝ) by positivity)).trans hh
  unfold saving at *
  linarith

theorem keep_bound (hy : 1 < y) (ha : ∀ n ∈ a, 0 ≤ x n)
    (hu : pairSum a x 2 ≤ exp (2*K*S y)) (hd : remote a x y σ ≤ exp (-c*y))
    (hf : exp (-c*y) ≤ exp (h*S y))
    (ht : exp (-(log 2)*η*S y^2) * exp (2*K*S y) ≤ exp (h*S y))
    (hh : 6*loss y*exp (h*S y) ≤ exp (F*S y))
    (he : exp (F*S y)/2 ≤ loss y * Gram.form a x) :
    exp (h*S y) ≤ close a x y σ η := by
  have hs := saved a x ha y σ η
  have h₁ := (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans ht
  apply le_of_mul_le_mul_left _ (loss_pos (zero_lt_one.trans hy))
  linarith only [hh,he,mul_le_mul_of_nonneg_left (show
    Gram.form a x ≤ close a x y σ η + 2*exp (h*S y) by linarith)
      (loss_pos (zero_lt_one.trans hy)).le]

end
end
end ConductorCutoffs.Resonator
