module

public import ConductorCutoffs.PrimitiveRR
public import ConductorCutoffs.KernelUnit

/-! # Main term and error of one primitive response in the discrepancy -/

namespace ConductorCutoffs.Signs
open Real Finset Filter ArithmeticFunction PrimeVariance
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {d e f g j k l m n p q r x z : ℕ} {a : ℤ} {X Y M N V Q D : ℝ}
open FreeNumerator
variable {F G : ℕ → ℝ}
variable {i t u v : ℕ} {u₀ v₀ : ℝ}

def responseSum (q : ℕ) (a : ℤ) (V N : ℝ) (m : ℕ) (F : ℕ → ℝ) :=
  ∑ n ∈ box N, (F n:ℂ) * kernel q a V V m n

def hit (q : ℕ) (V : ℝ) (f : ℕ) := if f ∣ q then multiplier q V V f else 0

def trial (a : ℤ) (q f m : ℕ) (V N : ℝ) :=
  ∑ r ∈ low q V, multiplier q V V r * (∑ n ∈ box N, joint a q r f m n)

theorem sample_eq [NeZero q] (ha : q.Coprime a.natAbs) (hm : m.Coprime q) (V N : ℝ) (f : ℕ) :
    responseSum q a V N m (fun n ↦ R a f (m*n)) =
      (((trial a q f m V N / q.totient):ℝ):ℂ) := by
  rw [trial]
  simp only [mul_sum]
  rw [sum_comm,Finset.sum_div,Complex.ofReal_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  by_cases hn : n.Coprime q
  · rw [real_expansion ha (hm.mul_left hn),← Complex.ofReal_mul,← mul_div_assoc,
      mul_sum]
    refine congrArg Complex.ofReal (congrArg (· / (q.totient:ℝ)) ?_)
    exact sum_congr rfl fun _ _ ↦ by rw [joint,ite_eq_left hn]; ring
  simp only [kernel_zero ha hn,joint,hn,ite_false,mul_zero,sum_const_zero,zero_div,
    Complex.ofReal_zero]

theorem trial_main (hq : 0 < q) (hv : (f:ℝ) ≤ V) (N : ℝ) :
    (∑ r ∈ low q V, multiplier q V V r * (N * target q r f)) =
      q.totient * (N * hit q V f * phi f) / q := by
  by_cases hf : f ∣ q
  · have hh := mem_low.mpr ⟨Nat.mem_divisors.mpr ⟨hf,hq.ne'⟩,hv⟩
    rw [sum_eq_single_of_mem f hh (fun i _ hi ↦ by simp [target,hi]),hit,ite_eq_left hf,
      target,ite_eq_left rfl]
    ring
  rw [hit,ite_eq_right hf,mul_zero,zero_mul,mul_zero,zero_div]
  exact sum_eq_zero fun i hi ↦ by
    have hu : i ≠ f := fun he ↦ hf (he ▸ low_dvd hi)
    simp [target,hu]

theorem trial_bound (hq : 0 < q) (hf : 0 < f) (hv : (f:ℝ) ≤ V)
    (ha : q.Coprime a.natAbs) (hb : f.Coprime a.natAbs) (hm : m.Coprime q) (hN : 0 ≤ N) :
    |trial a q f m V N - q.totient * (N * hit q V f * phi f) / q| ≤
      q.divisors.card * (V * (f * (((q.lcm f).divisors.card:ℝ) * 2))) := by
  have hp := (Nat.cast_nonneg f).trans hv
  rw [← trial_main hq hv,trial,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_filter_le q.divisors fun i : ℕ ↦ (i:ℝ) ≤ V)) (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun r hr ↦ ?_
  obtain ⟨hd,hh⟩ := mem_low.mp hr
  rw [← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (multiplier_abs ..)).trans
    ((rr hq hf (Nat.dvd_of_mem_divisors hd) ha hb hm hN).trans
      (mul_le_mul_of_nonneg_right hh (by positivity)))

theorem sample_error [NeZero q] (hf : 0 < f) (hv : (f:ℝ) ≤ V)
    (ha : q.Coprime a.natAbs) (hb : f.Coprime a.natAbs) (hm : m.Coprime q) (hN : 0 ≤ N) :
    ‖(q:ℂ)*responseSum q a V N m (fun n ↦ R a f (m*n)) -
      ((N * hit q V f * phi f:ℝ):ℂ)‖ ≤
      (q.divisors.card:ℝ)^2 * ((q.lcm f).divisors.card * (2 * V * f)) := by
  have hq := NeZero.pos q
  have hp := Nat.totient_pos.mpr hq
  have hp' : (0:ℝ) < q.totient := by exact_mod_cast hp
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  rw [sample_eq ha hm,← Complex.ofReal_natCast,← Complex.ofReal_mul,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  have he : (q:ℝ) * (trial a q f m V N / q.totient) - N * hit q V f * phi f =
      (q/q.totient:ℝ) * (trial a q f m V N - q.totient * (N * hit q V f * phi f) / q) := by
    field_simp
  rw [he,abs_mul,abs_of_pos (div_pos hq' hp')]
  exact (mul_le_mul ((div_le_iff₀ hp').mpr (totient_cost hq))
    (trial_bound hq hf hv ha hb hm hN) (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)

theorem sample_unit [NeZero q] (hf : 0 < f) (hv : (f:ℝ) ≤ V) (hu : V/4 ≤ phi f)
    (ha : q.Coprime a.natAbs) (hb : f.Coprime a.natAbs) (hm : m.Coprime q) (hN : 0 ≤ N) :
    ‖(q:ℂ)*responseSum q a V N m (fun n ↦ U a f (m*n)) -
      ((N * hit q V f * √(phi f):ℝ):ℂ)‖ ≤
      (q.divisors.card:ℝ)^2 * ((q.lcm f).divisors.card * (4 * V * √V)) := by
  have hp := (show (0:ℝ)<f by exact_mod_cast hf).trans_le hv
  have he : 0 < phi f := lt_of_lt_of_le (by positivity) hu
  have ht := sqrt_pos_of_pos he
  have hw : (N * hit q V f * √(phi f):ℝ) = N * hit q V f * phi f / √(phi f) := by
    rw [eq_div_iff ht.ne',mul_assoc _ (√(phi f)),← sq,sq_sqrt he.le]
  have hr : responseSum q a V N m (fun n ↦ U a f (m*n)) =
      responseSum q a V N m (fun n ↦ R a f (m*n))/(√(phi f):ℂ) := by
    simp only [responseSum,U,Complex.ofReal_div,Finset.sum_div,div_mul_eq_mul_div]
  rw [hr,hw,Complex.ofReal_div,← mul_div_assoc,← sub_div,norm_div,Complex.norm_real,
    Real.norm_of_nonneg ht.le,div_le_iff₀ ht]
  have hl : √V/2 ≤ √(phi f) := le_sqrt_of_sq_le (by rw [div_pow,sq_sqrt hp.le]; norm_num;exact hu)
  have hc : (f:ℝ) ≤ 2*√V*√(phi f) := hv.trans (by
    nlinarith [mul_le_mul_of_nonneg_left hl (sqrt_nonneg V),sq_sqrt hp.le])
  refine (sample_error hf hv ha hb hm hN).trans ?_
  rw [mul_assoc ((q.divisors.card:ℝ)^2),mul_assoc ((q.lcm f).divisors.card:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*V)).trans_eq (by ring)

end
end
end ConductorCutoffs.Signs
