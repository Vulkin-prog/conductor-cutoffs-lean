module

public import ConductorCutoffs.BlockCauchy

/-! # The second energy at a fixed reduced denominator

Only characters whose conductor divides d contribute. Keeping this
condition during the primitive transfer is essential for the weight
on the complementary factor.
-/

namespace ConductorCutoffs.Proj
open Finset FreeNumerator FreeNumerator.Conduct PrimeVariance
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {Q R Y F D X Z : ℝ} {q k d c : ℕ} {κ : Type*}

def allowed (R : ℝ) (q d : ℕ) := (box R).filter fun f ↦ f ∣ q ∧ f ∣ d

theorem V_at [NeZero q] (hd : denom q k = d) (c : ℕ) (F D R : ℝ)
    (β : ℕ → ℂ) (I : Finset ℕ) :
    V q c F D R β I k =
      project (pool (allowed R q d) q) (symbol q c F D d β I) k := by
  rw [V,hd,project,project]
  symm
  refine sum_subset (fun χ hχ ↦ mem_pool.mpr (mem_filter.mp (mem_pool.mp hχ)).1) ?_
  intro χ hχ h
  have he : coef χ k = 0 := by
    by_contra ht
    apply h
    exact mem_pool.mpr (mem_filter.mpr ⟨mem_pool.mp hχ,χ.conductor_dvd_level,
      hd ▸ support ht⟩)
  rw [he,mul_zero]

theorem symbol_le (q c d : ℕ) (F D : ℝ) (β : ℕ → ℂ) (I : Finset ℕ)
    (χ : DC q) : ‖symbol q c F D d β I χ‖ ≤ ‖twistI β I χ‖ := by
  rw [symbol,norm_mul,norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (sign_le ..)).trans (χ.norm_le_one _))

theorem pool_energy (q c d : ℕ) (F D R : ℝ) (β : ℕ → ℂ) (I : Finset ℕ) :
    ∑ χ ∈ pool (allowed R q d) q, ‖symbol q c F D d β I χ‖^2 ≤
      ∑ f ∈ allowed R q d, Sieve.packetSq β I f q := by
  refine le_trans (sum_le_sum fun χ _ ↦ pow_le_pow_left₀ (norm_nonneg _)
    (symbol_le q c d F D β I χ) 2) ?_
  rw [charges,filter_true_of_mem (fun _ hf ↦ (mem_filter.mp hf).2.1)]
  exact le_rfl

theorem price_phi (p : Logs X Z) (hr : 0 ≤ R) (hy : 0 < Y)
    (hd : d ∈ box Y) (hdx : (d:ℝ) ≤ 2*X) :
    2*R/d.totient ≤ 2*Z^2*(R/Y) := by
  have h := pos_box hd
  calc
    _ = 2*((d:ℝ)/d.totient)*(R/d) := by field_simp
    _ ≤ _ := by
      have hh := (mem_box hy.le).mp hd
      gcongr
      · exact p.phi h hdx
      · exact hh.1.le

theorem one_interval [NeZero q] (p : Logs X Z) (hr : 0 ≤ R) (hy : 0 < Y)
    (hd : d ∈ q.divisors) (hdy : d ∈ box Y) (hdx : (d:ℝ) ≤ 2*X)
    (c : ℕ) (F D : ℝ) (β : ℕ → ℂ) (I : Finset ℕ) :
    ∑ k ∈ range q with denom q k = d, ‖V q c F D R β I k‖^2 ≤
      2*Z^2*(R/Y) * ∑ f ∈ allowed R q d, Sieve.packetSq β I f q := by
  have he (χ) (h : χ ∈ pool (allowed R q d) q) : (χ.conductor:ℝ) ≤ 2*R :=
    le_box hr (mem_filter.mp (mem_pool.mp h)).1
  refine le_trans (le_of_eq (sum_congr rfl fun _ hk ↦ congrArg (fun z : ℂ ↦ ‖z‖^2)
    (V_at (mem_filter.mp hk).2 c F D R β I))) ?_
  refine (transfer_sq hd _ _ he).trans ?_
  exact mul_le_mul (price_phi p hr hy hdy hdx) (pool_energy ..)
    (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)

def packet (q : ℕ) (β : ℕ → ℂ) (T : Finset κ) (I : κ → Finset ℕ) (f : ℕ) :=
  ∑ i ∈ T, Sieve.packetSq β (I i) f q

theorem packet_nonneg (q : ℕ) (β : ℕ → ℂ) (T : Finset κ) (I : κ → Finset ℕ) (f : ℕ) :
    0 ≤ packet q β T I f := sum_nonneg fun _ _ ↦ Sieve.packet_nn ..

theorem second_at [NeZero q] (p : Logs X Z) (hr : 0 ≤ R) (hy : 0 < Y)
    (hd : d ∈ q.divisors) (hdy : d ∈ box Y) (hdx : (d:ℝ) ≤ 2*X)
    (c : ℕ) (F D : ℝ) (β : ℕ → ℂ) (T : Finset κ) (I : κ → Finset ℕ) :
    ∑ k ∈ range q with denom q k = d, ∑ i ∈ T, ‖V q c F D R β (I i) k‖^2 ≤
      2*Z^2*(R/Y) * ∑ f ∈ allowed R q d, packet q β T I f := by
  rw [sum_comm]
  refine (sum_le_sum fun i _ ↦ one_interval p hr hy hd hdy hdx c F D β (I i)).trans_eq ?_
  rw [← mul_sum,sum_comm]
  rfl

end
end
end ConductorCutoffs.Proj
