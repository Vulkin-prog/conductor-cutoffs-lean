module

public import ConductorCutoffs.FixedSieve

/-! # Disjoint moving intervals in the induced large sieve

The square root of the weight is included in the frequency. For this
reason the fixed-interval inequality can be passed directly to the
selection lemma on the binary interval tree of FreeNumerator.
-/

namespace ConductorCutoffs.Sieve
open Finset FreeNumerator FreeNumerator.Conduct PrimeVariance Real
open scoped Classical

@[expose] public section
noncomputable section

variable {W Z w : ℕ → ℝ} {X R Q N B : ℝ} {q f : ℕ} {κ : Type*}
    {T : Finset κ} {I : ℕ → κ → Finset ℕ}

abbrev Frequency := (q : ℕ) × (_f : ℕ) × DC q

def freqs (Q R : ℝ) : Finset Frequency :=
  (box Q).sigma fun q ↦ ((box R).filter (· ∣ q)).sigma fun f ↦
    univ.filter fun χ : DC q ↦ χ.conductor = f

def weighted (W w : ℕ → ℝ) (x : Frequency) (n : ℕ) :=
  (√(w x.2.1 * W (x.1 / x.2.1)) : ℂ) * x.2.2 n

theorem weighted_eq (hW : Weight W) (hw : ∀ f ∈ box R, 0 ≤ w f)
    (β : ℕ → ℂ) (J : ℕ → Finset ℕ) (Q : ℝ) :
    ∑ x ∈ freqs Q R, ‖∑ n ∈ J x.1, β n * weighted W w x n‖^2 =
      ∑ q ∈ box Q, ∑ f ∈ box R with f ∣ q, w f * (W (q/f) * packetSq β (J q) f q) := by
  rw [freqs,sum_sigma]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [sum_sigma]
  refine sum_congr rfl fun f hf ↦ ?_
  obtain ⟨hf,hd⟩ := mem_filter.mp hf
  have hn := mul_nonneg (hw f hf)
    (hW.nn (Nat.div_pos (Nat.le_of_dvd (pos_box hq) hd) (pos_box hf)))
  rw [packetSq,← mul_assoc,mul_sum]
  refine sum_congr rfl fun χ _ ↦ ?_
  simp only [weighted,twistI,mul_left_comm (β _),← mul_sum,norm_mul,mul_pow,
    Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt hn]

/-- Sum over the prescribed intervals, including both conductor weights. -/
def moving (Q R : ℝ) (W w : ℕ → ℝ) (β : ℕ → ℂ) (T : Finset κ)
    (I : ℕ → κ → Finset ℕ) :=
  ∑ q ∈ box Q, ∑ f ∈ box R with f ∣ q, w f *
    (W (q/f) * ∑ i ∈ T, packetSq β (I q i) f q)

theorem moving_eq (hW : Weight W) (hw : ∀ f ∈ box R, 0 ≤ w f)
    (β : ℕ → ℂ) (Q : ℝ) (T : Finset κ) (I : ℕ → κ → Finset ℕ) :
    ∑ x ∈ freqs Q R, ∑ i ∈ T, ‖∑ n ∈ I x.1 i, β n * weighted W w x n‖^2 =
      moving Q R W w β T I := by
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun i _ ↦ weighted_eq hW hw β (fun q ↦ I q i) Q) ?_
  rw [sum_comm,moving]
  exact sum_congr rfl fun q _ ↦ by rw [sum_comm]; simp only [← mul_sum]

theorem selected (hW : Weight W) (hZ : Tilt Z)
    (hq : 0 ≤ Q) (hx : Q ≤ X) (hr : 0 < R)
    (hw : ∀ f ∈ box R, 0 ≤ w f) (hb : 0 ≤ B) (hb' : PrimitiveBound N R B w)
    (T : Finset κ) :
    Tree.SelectedBound N (freqs Q R) T (commonCost X Q R B W Z N)
      (fun x _ n ↦ weighted W w x n) := by
  intro _ _ β
  rw [weighted_eq hW hw β (fun _ ↦ box N) Q]
  exact fixed_sieve hW hZ hq hx hr hw hb hb' β

theorem tree_height (hn : 1 ≤ N) (hx : N ≤ X) :
    ∃ i : ℕ, N ≤ (2:ℝ)^i ∧ ((i:ℝ)+1) ≤ 2*(1+log (2*X)) := by
  have ht : 1 ≤ 2*X := by linarith
  obtain ⟨j,hj,_,hh⟩ := exists_level hn (show N ≤ 2*X by linarith)
  refine ⟨j+1,by rw [pow_succ']; exact hh.le,?_⟩
  have hh' : j+1+1 ≤ ⌊2*log (2*X)⌋₊+2 := mem_range.mp hj
  have h : ((j+1:ℕ):ℝ)+1 ≤ (⌊2*log (2*X)⌋₊ : ℝ)+2 := by exact_mod_cast hh'
  linarith [Nat.floor_le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (log_nonneg ht))]

theorem moving_sieve (hW : Weight W) (hZ : Tilt Z)
    (hq : 0 ≤ Q) (hx : Q ≤ X) (hr : 0 < R) (hn : 1 ≤ N) (hnx : N ≤ X)
    (hw : ∀ f ∈ box R, 0 ≤ w f) (hb : 0 ≤ B) (hb' : PrimitiveBound N R B w)
    (hi : Tree.Separate N (box Q) T I) (β : ℕ → ℂ) :
    moving Q R W w β T I ≤
      8*(1+log (2*X))^2 * commonCost X Q R B W Z N * l2 (box N) β^2 := by
  obtain ⟨i,hd,hl⟩ := tree_height hn hnx
  have ha : Tree.Separate N (freqs Q R) T (fun x j ↦ I x.1 j) :=
    ⟨fun _ h ↦ hi.interval _ (mem_sigma.mp h).1,fun _ h ↦ hi.uniq _ (mem_sigma.mp h).1⟩
  have hc := commonCost_nn hW hZ hq hr.le hb X N
  rw [← moving_eq hW hw]
  refine (Tree.disjoint_bound ha (selected hW hZ hq hx hr hw hb hb' T) hc
    (by linarith) hd β).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hc) (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end
end
end ConductorCutoffs.Sieve
