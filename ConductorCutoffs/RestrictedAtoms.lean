module

public import ConductorCutoffs.PacketMajorant

/-! # The restricted kernel at exact conductors and denominators -/

namespace ConductorCutoffs.Restricted
open Finset FreeNumerator FreeNumerator.Conduct Real Sieve
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open PrimeVariance Proj

def atom (q c : ℕ) (F D : ℝ) (f d m n : ℕ) :=
  ∑ k ∈ range q with denom q k = d, conj (ray q k m) *
    ∑ χ : DC q with χ.conductor = f, coeff q c F D n k χ

def kept (A : Set ℕ) (q : ℕ) := q.divisors.filter (· ∈ A)
def dens (q f : ℕ) := q.divisors.filter (f ∣ ·)

/-- The numerator of the projected kernel, before dividing by q. -/
def numerator (A : Set ℕ) (q c : ℕ) (F D : ℝ) (m n : ℕ) :=
  ∑ f ∈ kept A q, ∑ d ∈ dens q f, atom q c F D f d m n

def Tsum (A : Set ℕ) (z : Data) (u : Region) (F D : ℝ) (q : ℕ) :=
  domain z.β (u.I q) (u.J q) (u.h q)
    (fun m n ↦ z.α q m * numerator A q (z.c q) F D m n) / (q:ℂ)

variable {q c d f : ℕ} {F D R Y Q : ℝ}

theorem atom_zero [NeZero q] (hn : ¬ f ∣ d) (c : ℕ) (F D : ℝ) (m n : ℕ) :
    atom q c F D f d m n = 0 := by
  refine sum_eq_zero fun k hk ↦ mul_eq_zero_of_right _ (sum_eq_zero fun χ hχ ↦ ?_)
  have hu : coef χ k = 0 := by
    by_contra ht
    apply hn
    rw [← (mem_filter.mp hχ).2,← (mem_filter.mp hk).2]
    exact support ht
  rw [coeff,hu,mul_zero]

theorem fixed_conductor [NeZero q] (f c : ℕ) (F D : ℝ) (m n : ℕ) :
    ∑ d ∈ dens q f, atom q c F D f d m n =
      ∑ k ∈ range q, conj (ray q k m) *
        ∑ χ : DC q with χ.conductor = f, coeff q c F D n k χ := by
  rw [dens,sum_filter_of_ne (fun d _ h ↦ by_contra fun hh ↦ h (atom_zero hh ..))]
  unfold atom
  rw [sum_blocks,filter_true_of_mem]
  exact fun k _ ↦ Nat.mem_divisors.mpr ⟨den_dvd q k,NeZero.ne _⟩

theorem numerator_eq [NeZero q] (A : Set ℕ) (c : ℕ) (F D : ℝ) (m n : ℕ) :
    numerator A q c F D m n =
      ∑ k ∈ range q, conj (ray q k m) *
        ∑ χ : DC q with χ.conductor ∈ A, coeff q c F D n k χ := by
  simp only [numerator,fixed_conductor]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← mul_sum,sum_blocks]
  refine congrArg (_ * ·) (sum_congr (filter_congr fun χ _ ↦ ?_) fun _ _ ↦ rfl)
  rw [kept,mem_filter,and_iff_right
    (Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne _⟩)]

theorem unfiltered [NeZero q] (hc : c.Coprime q) (F D : ℝ) (m n : ℕ) :
    numerator Set.univ q c F D m n = (q:ℂ) * kernelQ q c F D m n := by
  rw [numerator_eq,kernelQ,expansion hc]
  simp

def conductors (A : Set ℕ) (q : ℕ) (R : ℝ) := (kept A q).filter (· ∈ box R)
def denominators (q f : ℕ) (Y : ℝ) := (dens q f).filter (· ∈ box Y)

def part (A : Set ℕ) (q c : ℕ) (F D R Y : ℝ) (m n : ℕ) :=
  ∑ f ∈ conductors A q R, ∑ d ∈ denominators q f Y, atom q c F D f d m n

theorem split_numerator (hq : (q:ℝ) ≤ 2*Q) (A : Set ℕ) (c : ℕ) (F D : ℝ) (m n : ℕ) :
    numerator A q c F D m n = ∑ R ∈ bands Q, ∑ Y ∈ bands Q, part A q c F D R Y m n := by
  have he (f : ℕ) (hf : f ∈ q.divisors) : 0 < f ∧ (f:ℝ) ≤ 2*Q :=
    ⟨Nat.pos_of_mem_divisors hf,(Nat.cast_le.mpr (Nat.divisor_le hf)).trans hq⟩
  have hu (f : ℕ) : ∑ Y ∈ bands Q, ∑ d ∈ denominators q f Y, atom q c F D f d m n =
      ∑ d ∈ dens q f, atom q c F D f d m n :=
    bands_sum _ _ id (fun d hd ↦ he d (mem_filter.mp hd).1)
  have ht (R : ℝ) : ∑ Y ∈ bands Q, part A q c F D R Y m n =
      ∑ f ∈ conductors A q R, ∑ d ∈ dens q f, atom q c F D f d m n := by
    unfold part
    rw [sum_comm]
    exact sum_congr rfl fun f _ ↦ hu f
  simp_rw [ht]
  exact (bands_sum (kept A q) (fun f ↦ ∑ d ∈ dens q f, atom q c F D f d m n) id
    (fun f hf ↦ he f (mem_filter.mp hf).1)).symm

theorem part_zero [NeZero q] (hr : 0 < R) (hy : 0 < Y) (hv : ¬ valid F D R Y)
    (A : Set ℕ) (c m n : ℕ) : part A q c F D R Y m n = 0 := by
  refine sum_eq_zero fun f hf ↦ sum_eq_zero fun d hd ↦ sum_eq_zero fun k hk ↦
    mul_eq_zero_of_right _ (sum_eq_zero fun χ hχ ↦ ?_)
  have h1 : χ ∈ pool (box R) q := mem_pool.mpr ((mem_filter.mp hχ).2.symm ▸ (mem_filter.mp hf).2)
  have h2 : k ∈ keys Y q := mem_filter.mpr
    ⟨(mem_filter.mp hk).1,(mem_filter.mp hk).2.symm ▸ (mem_filter.mp hd).2⟩
  exact by_contra fun h ↦ hv (valid_of_coeff hr hy h2 h1 h)

end
end
end ConductorCutoffs.Restricted
