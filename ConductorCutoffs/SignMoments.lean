module

public import ConductorCutoffs.SignPowers
public import ConductorCutoffs.SignOrthogonal

/-! # High moments of a centered linear form in biased signs -/

namespace ConductorCutoffs.Cube
open Real Finset Filter
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {s t x z : Finset ℕ} {u v : ℕ → ℝ} {i j r : ℕ}
variable {α β : Type*}

def centered (s : Finset ℕ) (u b : ℕ → ℝ) (x : Sample) :=
  ∑ i ∈ s, b i * (bit x i - u i)

theorem centered_jump (hi : i ∈ s) (hx : x ⊆ s.erase i) (u b : ℕ → ℝ) :
    centered s u b (insert i x) - centered s u b x = 2*b i := by
  have hh : i ∉ x := fun h ↦ notMem_erase i s (hx h)
  rw [centered,centered,← sum_sub_distrib,sum_eq_single_of_mem i hi]
  · simp [bit,hh]
    ring
  exact fun j _ hj ↦ by simp [bit,hj]

theorem Legal.term (h : Legal s u) (hi : i ∈ s) (b : ℕ → ℝ) (r : ℕ) :
    E s u (fun x ↦ b i * (bit x i - u i)*centered s u b x ^ (2*r+1)) ≤
      4*((2*r+1:ℕ):ℝ)*b i^2 * E s u (fun x ↦ centered s u b x ^ (2*r)) := by
  rw [E_condition hi,E_condition hi,← E_mul]
  refine (h.sub (erase_subset i s)).mono fun x hx ↦ ?_
  have hh : i ∉ x := fun h ↦ notMem_erase i s (hx h)
  have he : bit x i = -1 := ite_eq_right hh
  have he' : bit (insert i x) i = 1 := ite_eq_left (mem_insert_self ..)
  simp only [smul_eq_mul,he,he']
  exact two_point (h.range hi) rfl (centered_jump hi hx u b) r

theorem Legal.step (h : Legal s u) (b : ℕ → ℝ) (r : ℕ) :
    E s u (fun x ↦ centered s u b x ^ (2*(r+1))) ≤
      4*((2*r+1:ℕ):ℝ)*(∑ i ∈ s, b i^2) * E s u (fun x ↦ centered s u b x ^ (2*r)) := by
  have he (x : Sample) : centered s u b x ^ (2*(r+1)) =
      ∑ i ∈ s, b i * (bit x i-u i)*centered s u b x^(2*r+1) := by
    rw [← sum_mul,← show centered s u b x = ∑ i ∈ s, b i * (bit x i-u i) from rfl,← pow_succ',show 2*(r+1)=2*r+1+1 by omega]
  simp only [he,E_sum,Finset.mul_sum,sum_mul]
  exact sum_le_sum fun i hi ↦ h.term hi b r

theorem Legal.moment (h : Legal s u) (b : ℕ → ℝ) (r : ℕ) :
    E s u (fun x ↦ centered s u b x ^ (2*r)) ≤ (8*r*(∑ i ∈ s, b i^2))^r := by
  induction r with
  | zero => simp [E_const]
  | succ r ih =>
    have hn : 0 ≤ ∑ i ∈ s, b i^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    refine (h.step b r).trans ?_
    rw [pow_succ']
    refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hn) (ih.trans ?_)
      (h.nn fun _ _ ↦ by rw [pow_mul]; positivity) (by positivity)
    · push_cast
      linarith
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by push_cast;linarith) hn) _

theorem moment (s : Finset ℕ) (b : ℕ → ℝ) (r : ℕ) :
    fair s (fun x ↦ lin s b x ^ (2*r)) ≤ (8*r*(∑ i ∈ s, b i^2))^r := by
  simpa only [centered,Pi.zero_apply,sub_zero,lin,fair] using (legal_zero s).moment b r

end
end
end ConductorCutoffs.Cube
