module

public import ConductorCutoffs.ResonatorFour

/-! # Exact normalization and the tilted two-variable resonator identity -/

namespace ConductorCutoffs.Resonator
open Real Finset Filter Primes
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {s a b : Finset ℕ} {m n p : ℕ} {R : ℕ → ℝ} {y z : ℝ}

def denominator (s : Finset ℕ) (R : ℕ → ℝ) := ∏ p ∈ s, (1+R p^2)

/-- The coefficient on the specified support. -/
def coeff (s : Finset ℕ) (R : ℕ → ℝ) (n : ℕ) :=
  (∏ p ∈ n.primeFactors, R p) / √(denominator s R)

def pair (x : ℕ → ℝ) (z : ℝ) (m n : ℕ) := x m*x n*gcdKernel m n*z^delta m n

def pairSum (s : Finset ℕ) (x : ℕ → ℝ) (z : ℝ) :=
  ∑ m ∈ s, ∑ n ∈ s, pair x z m n

def deform (x : ℕ → ℝ) (z : ℝ) (L H : ℕ → ℝ) (m n : ℕ) :=
  pair x z m n * (∏ p ∈ m.primeFactors, L p) * ∏ p ∈ (gap m n).primeFactors, H p

def localTerm (R : ℕ → ℝ) (z : ℝ) (L H : ℕ → ℝ) (p : ℕ) :=
  (1 + R p ^ 2 * L p + z*R p/√(p:ℝ)*L p + z*R p/√(p:ℝ)*H p) / (1 + R p ^ 2)

theorem denominator_ge (s : Finset ℕ) (R : ℕ → ℝ) : 1 ≤ denominator s R :=
  one_le_prod₀ fun _ _ ↦ le_add_of_nonneg_right (sq_nonneg _)

theorem coeff_nn (h : Primal s) (hr : ∀ p ∈ s, 0 ≤ R p) (hn : n ∈ support s) :
    0 ≤ coeff s R n :=
  div_nonneg (prod_nonneg fun _ hp ↦ hr _ ((h.mem.mp hn).2 hp)) (sqrt_nonneg _)

theorem pair_nn {x : ℕ → ℝ} (hm : 0 ≤ x m) (hn : 0 ≤ x n) (hz : 0 ≤ z) :
    0 ≤ pair x z m n :=
  mul_nonneg (mul_nonneg (mul_nonneg hm hn) (gcdKernel_nonneg _ _)) (pow_nonneg hz _)

theorem pair_comm (x : ℕ → ℝ) (z : ℝ) (m n : ℕ) : pair x z m n = pair x z n m := by
  rw [pair,pair,gcdKernel,gcdKernel,Nat.gcd_comm m,mul_comm (m:ℝ),mul_comm (x m),delta_comm]

theorem pairSum_one (s : Finset ℕ) (x : ℕ → ℝ) : pairSum s x 1 = Gram.form s x := by
  simp [pairSum,pair,Gram.form,Gram.bilinear]

theorem normalized (h : Primal s) (R : ℕ → ℝ) : Gram.energy (support s) (coeff s R) = 1 := by
  have hd := zero_lt_one.trans_le (denominator_ge s R)
  rw [Gram.energy,support,sum_image h.inj]
  have he (a) (ha : a ∈ s.powerset) :
      coeff s R (value a) ^ 2 = (∏ p ∈ a, R p ^ 2) / denominator s R := by
    rw [coeff,(h.mono (mem_powerset.mp ha)).factors,div_pow,sq_sqrt hd.le,prod_pow]
  rw [sum_congr rfl he,← Finset.sum_div,← prod_one_add]
  exact div_self hd.ne'

theorem deform_value (ha : Primal a) (hb : Primal b) (s : Finset ℕ)
    (R L H : ℕ → ℝ) (z : ℝ) :
    deform (coeff s R) z L H (value a) (value b) =
      ((∏ p ∈ a ∩ b, R p ^ 2 * L p) *
       (∏ p ∈ a \ b, z * R p / √(p:ℝ) * L p) *
       (∏ p ∈ b \ a, z * R p / √(p:ℝ) * H p)) / denominator s R := by
  have he : gap (value a) (value b) = value (b \ a) := by
    simpa only [ha.factors,hb.factors] using (gap_value ha.sq hb.sq).symm
  have he' : gap (value b) (value a) = value (a \ b) := by
    simpa only [ha.factors,hb.factors] using (gap_value hb.sq ha.sq).symm
  rw [split_product,deform,pair,delta,coeff,coeff,kernel_gap ha.pos hb.pos,gap_factors ha.sq hb.sq,
    gap_factors hb.sq ha.sq,ha.factors,hb.factors,he,he',div_mul_div_comm,
    mul_self_sqrt (zero_le_one.trans (denominator_ge s R))]
  ring

theorem product (h : Primal s) (R L H : ℕ → ℝ) (z : ℝ) :
    (∑ m ∈ support s, ∑ n ∈ support s, deform (coeff s R) z L H m n) =
      ∏ p ∈ s, localTerm R z L H p := by
  let l := fun p : ℕ ↦ z * R p / √(p:ℝ) * L p
  let r := fun p : ℕ ↦ z * R p / √(p:ℝ) * H p
  let c := fun p : ℕ ↦ R p ^ 2 * L p
  unfold localTerm
  rw [prod_div_distrib,← four_sum s l r c]
  simp only [support,sum_image h.inj,Finset.sum_div]
  refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
  rw [deform_value (h.mono (mem_powerset.mp ha)) (h.mono (mem_powerset.mp hb)),
    four_eq (mem_powerset.mp ha) (mem_powerset.mp hb)]
  rfl

theorem identity (h : Primal s) (R : ℕ → ℝ) (z : ℝ) :
    pairSum (support s) (coeff s R) z =
      ∏ p ∈ s, (1 + 2*z*R p/(√(p:ℝ)*(1+R p^2))) := by
  have he := product h R (fun _ ↦ 1) (fun _ ↦ 1) z
  simp only [deform,prod_const_one,mul_one] at he
  refine he.trans (prod_congr rfl fun p hp ↦ ?_)
  have := (h p hp).pos
  unfold localTerm
  field_simp
  ring

end
end
end ConductorCutoffs.Resonator
