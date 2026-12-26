module

public import ConductorCutoffs.CofactorPair

/-! # The weighted incidence operator in Proposition 9.4 -/

namespace ConductorCutoffs.Restricted
open Finset FreeNumerator FreeNumerator.Conduct Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

/-- The factor on an edge (q,f) of the incidence matrix. -/
def edge (q f : ℕ) := if f ∣ q then tau 2 (q/f) else 0

def inc (A : Finset ℕ) (x : ℕ → ℝ) (q : ℕ) := action A (flip edge) x q

variable {A B : Finset ℕ} {X Q R Z K : ℝ} {q f : ℕ}

theorem size_fact (hq : 0 < Q) (hx : Q ≤ X) (hr : 0 < R)
    (hu : q ∈ box Q) (hv : f ∈ box R) (hd : f ∣ q) :
    0 < q/f ∧ ((q/f:ℕ):ℝ) ≤ 2*X ∧ ((q/f:ℕ):ℝ) ≤ 2*Q/R := by
  refine ⟨Nat.div_pos (Nat.le_of_dvd (pos_box hu) hd) (pos_box hv),
    (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans ((le_box hq.le hu).trans (by linarith)),?_⟩
  rw [Nat.cast_div hd (by have := pos_box hv; positivity)]
  gcongr
  · exact le_box hq.le hu
  · exact ((mem_box hr.le).mp hv).1.le

theorem row (p : Logs X Z) (hq : 0 < Q) (hx : Q ≤ X) (hr : 0 < R)
    (ha : A ⊆ box R) (i : ℕ) (hi : i ∈ box Q) (j : ℕ) (hj : j ∈ box Q) :
    gram A edge i j ^ 2 ≤ (2*Q/R * Z^16)^2 * rate i j := by
  let S := A.filter (fun f ↦ f ∣ i ∧ f ∣ j)
  have he : gram A edge i j = ∑ f ∈ S, tau 2 (i/f) * tau 2 (j/f) := by
    unfold gram S
    rw [sum_filter]
    refine sum_congr rfl fun f _ ↦ ?_
    by_cases h : f ∣ i <;> by_cases k : f ∣ j <;> simp [edge,h,k]
  have hip := pos_box hi
  have hjp := pos_box hj
  rw [he]
  refine weighted_pair p (by positivity) hip hjp (s := fun f ↦ i/f) (t := fun f ↦ j/f) ?_ ?_
  · intro f hf g hg e
    have hh (f : ℕ) (hf : f ∈ S) : i/(i/f) = f :=
      Nat.div_div_self (mem_filter.mp hf).2.1 hip.ne'
    exact (hh f hf).symm.trans ((congrArg (i / ·) e).trans (hh g hg))
  · intro f hf
    obtain ⟨ha',hd,hd'⟩ := mem_filter.mp hf
    obtain ⟨h1,h2,h3⟩ := size_fact hq hx hr hi (ha ha') hd
    obtain ⟨h4,_,h5⟩ := size_fact hq hx hr hj (ha ha') hd'
    have hp := pos_box (ha ha')
    refine ⟨h1,h4,h2,h3,h5,?_⟩
    rw [Nat.cast_div hd (by positivity),Nat.cast_div hd' (by positivity),
      div_div_div_cancel_right₀ (by positivity)]

theorem col (p : Logs X Z) (hq : 0 < Q) (hx : Q ≤ X) (hr : 0 < R)
    (hb : B ⊆ box Q) (i : ℕ) (hi : i ∈ box R) (j : ℕ) (hj : j ∈ box R) :
    gram B (flip edge) i j ^ 2 ≤ (2*Q/R * Z^16)^2 * rate i j := by
  let S := B.filter (fun q ↦ i ∣ q ∧ j ∣ q)
  have he : gram B (flip edge) i j = ∑ q ∈ S, tau 2 (q/j) * tau 2 (q/i) := by
    unfold gram S
    rw [sum_filter]
    refine sum_congr rfl fun q _ ↦ ?_
    by_cases h : i ∣ q <;> by_cases k : j ∣ q <;> simp [flip,edge,h,k,mul_comm]
  have hip := pos_box hi
  have hjp := pos_box hj
  rw [he]
  refine weighted_pair p (by positivity) hip hjp (s := fun q ↦ q/j) (t := fun q ↦ q/i) ?_ ?_
  · intro q hq' r hr' e
    have hh (q : ℕ) (hq' : q ∈ S) : q/j * j = q := Nat.div_mul_cancel (mem_filter.mp hq').2.2
    exact (hh q hq').symm.trans ((congrArg (· * j) e).trans (hh r hr'))
  · intro q hh
    obtain ⟨hb',hd,hd'⟩ := mem_filter.mp hh
    obtain ⟨h1,h2,h3⟩ := size_fact hq hx hr (hb hb') hj hd'
    obtain ⟨h4,_,h5⟩ := size_fact hq hx hr (hb hb') hi hd
    have hp := pos_box (hb hb')
    refine ⟨h1,h4,h2,h3,h5,?_⟩
    rw [Nat.cast_div hd (by positivity),Nat.cast_div hd' (by positivity)]
    field_simp

theorem incidence_norm (p : Logs X Z) (hq : 0 < Q) (hx : Q ≤ X) (hr : 0 < R)
    (ha : A ⊆ box R) (hb : B ⊆ box Q) (hax : A ⊆ upto (2*X))
    (hk : K ≤ Z) (h : bounded A K ∨ bounded B K) (x : ℕ → ℝ) :
    ∑ q ∈ B, inc A x q ^ 2 ≤ (Z^35 * (Q/R)) * ∑ f ∈ A, x f ^ 2 := by
  have hz := p.pos
  have ht : 2*Q/R * Z^16 * Z^18 ≤ Z^35 * (Q/R) := by
    calc
      _ = 2 * (Z^34 * (Q/R)) := by ring
      _ ≤ Z * (Z^34 * (Q/R)) := mul_le_mul_of_nonneg_right
        ((by norm_num : (2:ℝ) ≤ 2^20).trans p.big) (by positivity)
      _ = _ := by ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (sum_nonneg fun _ _ ↦ sq_nonneg _))
  rcases h with h|h
  · exact gram_estimate p h hax hk (by positivity)
      (fun i hi j hj ↦ col p hq hx hr hb i (ha hi) j (ha hj)) x
  · have hs : B ⊆ upto (2*X) := by
      intro q hh
      have hp := p.xp
      exact (mem_upto (by positivity)).mpr ⟨pos_box (hb hh),(le_box hq.le (hb hh)).trans (by linarith)⟩
    exact transpose (by positivity) (gram_estimate p h hs hk (by positivity)
      (fun i hi j hj ↦ row p hq hx hr ha i (hb hi) j (hb hj))) x

end
end
end ConductorCutoffs.Restricted
