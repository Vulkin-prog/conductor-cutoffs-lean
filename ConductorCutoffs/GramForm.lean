module

public import ConductorCutoffs.Ratios

/-! # Totient factorization and positivity of the normalized GCD kernel -/

namespace ConductorCutoffs.Gram
open Real Finset Filter
open scoped Matrix.Norms.L2Operator
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {d e j M : ℕ} {s t : Finset ℕ} {x y : ℕ → ℝ}

def entry (j d : ℕ) := if j ∣ d then √(j.totient:ℝ) / √(d:ℝ) else 0

def row (s : Finset ℕ) (x : ℕ → ℝ) (j : ℕ) := ∑ d ∈ s, x d * entry j d

def bilinear (s t : Finset ℕ) (x y : ℕ → ℝ) :=
  ∑ d ∈ s, ∑ e ∈ t, x d * y e * gcdKernel d e

def form (s : Finset ℕ) (x : ℕ → ℝ) := bilinear s s x x

def energy (s : Finset ℕ) (x : ℕ → ℝ) := ∑ d ∈ s, (x d)^2

/-- All indices are positive and at most M. -/
def Range (s : Finset ℕ) (M : ℕ) := ∀ d ∈ s, 0 < d ∧ d ≤ M

theorem Range.subset (h : Range s M) (ht : t ⊆ s) : Range t M :=
  fun d hd ↦ h d (ht hd)

theorem entry_mul (hd : 0 < d) (hu : d ≤ M) (e : ℕ) :
    (∑ j ∈ Ioc 0 M, entry j d * entry j e) = gcdKernel d e := by
  have hp := Nat.gcd_pos_of_pos_left e hd
  have he : (Ioc 0 M).filter (fun j ↦ j ∣ d ∧ j ∣ e) = (d.gcd e).divisors := by
    ext j
    rw [mem_filter,mem_Ioc,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun h ↦ ⟨h.2,hp.ne'⟩,fun h ↦
      ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hd,(Nat.le_of_dvd hd h.1.1).trans hu⟩,h.1⟩⟩
  have hg : (∑ j ∈ (d.gcd e).divisors, (j.totient : ℝ)) = d.gcd e := by
    exact_mod_cast Nat.sum_totient _
  rw [gcdKernel,← hg,← he,Finset.sum_div,sum_filter,sqrt_mul (Nat.cast_nonneg _)]
  refine sum_congr rfl fun j _ ↦ ?_
  unfold entry
  by_cases h : j ∣ d
  · rw [ite_eq_left h]
    by_cases h' : j ∣ e
    · rw [ite_eq_left h',ite_eq_left ⟨h,h'⟩,div_mul_div_comm,mul_self_sqrt (Nat.cast_nonneg _)]
    simp [h']
  simp [h]

theorem gram (hs : Range s M) (t : Finset ℕ) (x y : ℕ → ℝ) :
    bilinear s t x y = ∑ j ∈ Ioc 0 M, row s x j * row t y j := by
  unfold bilinear row
  simp only [sum_mul]
  rw [sum_comm (s := Ioc 0 M)]
  refine sum_congr rfl fun d hd ↦ ?_
  simp only [mul_sum]
  rw [sum_comm (s := Ioc 0 M)]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [← entry_mul (hs d hd).1 (hs d hd).2 e,mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem gram_sq (hs : Range s M) (x : ℕ → ℝ) :
    form s x = ∑ j ∈ Ioc 0 M, row s x j ^ 2 := by
  simp only [form,gram hs,sq]

theorem form_nn (hs : Range s M) (x : ℕ → ℝ) : 0 ≤ form s x := by
  rw [gram_sq hs]
  exact sum_nonneg fun _ _ ↦ sq_nonneg _

theorem energy_nn (s : Finset ℕ) (x : ℕ → ℝ) : 0 ≤ energy s x :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem cauchy (hs : Range s M) (ht : Range t M) (x y : ℕ → ℝ) :
    bilinear s t x y ≤ √(form s x) * √(form t y) := by
  rw [gram hs,gram_sq hs,gram_sq ht]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

end
end
end ConductorCutoffs.Gram
