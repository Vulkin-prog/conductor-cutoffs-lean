module

public import ConductorCutoffs.ComparisonUpper
public import ConductorCutoffs.ClassFourier

/-! # Full rectangles and the selection of local coefficients -/

namespace ConductorCutoffs.Examples
open Finset FreeNumerator PrimeVariance Real
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open FreeNumerator.Conduct

def full (M N : ℝ) : Region := ⟨fun _ ↦ box N,fun _ ↦ box M,fun _ _ ↦ 2*M⟩

def form (M N F D : ℝ) (q c : ℕ) (α β : ℕ → ℂ) :=
  ∑ n ∈ box N, β n * ∑ m ∈ box M, α m * kernel q c F D m n

variable {X M N Q F D : ℝ} {β : ℕ → ℂ} {q : ℕ}

theorem whole (M : ℝ) : Segment M (box M) := by
  refine ⟨Subset.rfl,fun _ hi _ hj _ hik hkj ↦ mem_Ioc.mpr
    ⟨lt_of_lt_of_le (mem_Ioc.mp hi).1 hik,le_trans hkj (mem_Ioc.mp hj).2⟩⟩

theorem full_ok (M N Q : ℝ) : Region.Ok (full M N) M N Q :=
  ⟨fun _ _ ↦ whole _,fun _ _ ↦ whole _,fun _ _ ↦ Or.inl (fun _ _ _ _ _ ↦ le_rfl)⟩

theorem discrepancy_full [NeZero q] (hm : 0 ≤ M) (z : Data) (N F D : ℝ) :
    discrepancy z (full M N) F D q = form M N F D q (z.c q) (z.α q) z.β := by
  simp only [discrepancy,Csum,Hsum,full,domain_rectangle hm (whole M),rectangle,form,
    kernel_cast (Int.cast_natCast _),mul_sub,sum_sub_distrib]

/-- At each modulus one is free to choose the class and the m weights.
The n weights are chosen first, and are kept throughout the dyad. -/
theorem assemble (b : Parameters X M N Q F D) (hb : l2 (box N) β ≤ √N)
    (w : ℕ → ℝ)
    (hw : ∀ q ∈ box Q, 0 < w q → ∃ (c : ℕ) (α : ℕ → ℂ), c.Coprime q ∧
      l2 (box M) α ≤ √M ∧ w q ≤ (Q/X*‖form M N F D q c α β‖)^2) :
    ∃ z : Data, z.Ok M N Q ∧ z.β = β ∧
      (∑ q ∈ box Q, w q) / Q ≤ errorMean X Q F D 2 z (full M N) ^ 2 := by
  have hh (q : ℕ) : ∃ (c : ℕ) (α : ℕ → ℂ), c.Coprime q ∧ l2 (box M) α ≤ √M ∧
      (q ∈ box Q → w q ≤ (Q/X*‖form M N F D q c α β‖)^2) := by
    by_cases h : q ∈ box Q ∧ 0 < w q
    · obtain ⟨c,α,hc,ha,he⟩ := hw q h.1 h.2
      exact ⟨c,α,hc,ha,fun _ ↦ he⟩
    exact ⟨1,fun _ ↦ 0,Nat.coprime_one_left _,by simp [l2],fun hq ↦
      (not_lt.mp fun ht ↦ h ⟨hq,ht⟩).trans (sq_nonneg _)⟩
  choose c α hc ha he using hh
  let z : Data := ⟨α,β,c⟩
  refine ⟨z,⟨fun q _ ↦ hc q,hb,fun q _ ↦ ha q⟩,rfl,?_⟩
  rw [errorMean,moment_sq _ _ _ _ _ b.qp.le b.xp.le,div_self (by norm_num : (2:ℝ) ≠ 0),
    Real.rpow_one]
  refine div_le_div_of_nonneg_right (sum_le_sum fun q hq ↦ ?_) b.qp.le
  let : NeZero q := ⟨(pos_box hq).ne'⟩
  rw [sizeAt,discrepancy_full b.mp.le,Real.rpow_two]
  exact he q hq

def spike (X : ℝ) (j m : ℕ) : ℂ := if m = j then (√X:ℂ) else 0

theorem spike_ok (hx : 0 ≤ X) {j : ℕ} (hj : j ∈ box X) :
    l2 (box X) (spike X j) = √X := by
  rw [l2,sum_eq_single_of_mem j hj]
  · simp [spike, Real.sq_sqrt hx]
  · intro i _ h
    simp [spike,h]

theorem spike_form {n : ℕ} (h : 0 ≤ N) (hn : n ∈ box N) (M F D : ℝ) (q c : ℕ) (α : ℕ → ℂ) :
    ‖form M N F D q c α (spike N n)‖^2 =
      N * ‖∑ m ∈ box M, α m * kernel q c F D m n‖^2 := by
  simp only [form,spike,ite_mul,zero_mul,sum_ite_eq',hn,ite_true,norm_mul,mul_pow,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_sqrt h]

end
end
end ConductorCutoffs.Examples
