module

public import ConductorCutoffs.GramPartition
public import ConductorCutoffs.Empirical

/-! # Squarefree subproducts and the two directed sets of missing primes -/

namespace ConductorCutoffs.Resonator
open Real Finset Filter Primes
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {s a b : Finset ℕ} {m n p : ℕ} {R : ℕ → ℝ} {y z : ℝ}

def Primal (s : Finset ℕ) := ∀ p ∈ s, Nat.Prime p

def value (a : Finset ℕ) : ℕ := ∏ p ∈ a, p

def support (s : Finset ℕ) := s.powerset.image value

def gap (m n : ℕ) := n / m.gcd n

def delta (m n : ℕ) := (gap m n).primeFactors.card + (gap n m).primeFactors.card

def omega (n : ℕ) := n.primeFactors.card

theorem Primal.mono (h : Primal s) (ha : a ⊆ s) : Primal a := fun p hp ↦ h p (ha hp)

theorem Primal.pos (h : Primal s) : 0 < value s :=
  prod_pos fun p hp ↦ (h p hp).pos

theorem Primal.factors (h : Primal s) : (value s).primeFactors = s :=
  Nat.primeFactors_prod h

theorem Primal.sq (h : Primal s) : Squarefree (value s) := by
  have hh := Nat.squarefree_prod_primeFactors (value s)
  rwa [h.factors] at hh

theorem value_factors (hn : Squarefree n) : value n.primeFactors = n :=
  Nat.prod_primeFactors_of_squarefree hn

theorem Primal.inj (h : Primal s) : Set.InjOn value ↑s.powerset := by
  intro a ha b hb he
  exact (h.mono (mem_powerset.mp ha)).factors.symm.trans
    ((congrArg Nat.primeFactors he).trans (h.mono (mem_powerset.mp hb)).factors)

theorem Primal.mem (h : Primal s) :
    n ∈ support s ↔ Squarefree n ∧ n.primeFactors ⊆ s := by
  constructor
  · intro hn
    obtain ⟨a,hs,rfl⟩ := mem_image.mp hn
    have hu := mem_powerset.mp hs
    have hh := h.mono hu
    exact ⟨hh.sq,by rwa [hh.factors]⟩
  · rintro ⟨hn,hs⟩
    exact mem_image.mpr ⟨n.primeFactors,mem_powerset.mpr hs,value_factors hn⟩

theorem gap_dvd (m n : ℕ) : gap m n ∣ n := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right ..)

theorem gap_pos (m : ℕ) (hn : 0 < n) : 0 < gap m n :=
  Nat.pos_of_dvd_of_pos (gap_dvd ..) hn

theorem gap_factors (hm : Squarefree m) (hn : Squarefree n) :
    (gap m n).primeFactors = n.primeFactors \ m.primeFactors := by
  rw [gap,Nat.gcd_comm,Nat.primeFactors_div_gcd hn hm.ne_zero]

theorem gap_value (hm : Squarefree m) (hn : Squarefree n) :
    value (n.primeFactors \ m.primeFactors) = gap m n := by
  rw [← gap_factors hm hn]
  exact value_factors (hn.squarefree_of_dvd (gap_dvd ..))

theorem gap_mul (m n : ℕ) : m.gcd n * gap m n = n :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)

theorem kernel_gap (hm : 0 < m) (hn : 0 < n) :
    gcdKernel m n = 1/√(gap n m:ℝ) * (1/√(gap m n:ℝ)) := by
  have he : m.gcd n * gap n m = m := by rw [Nat.gcd_comm]; exact gap_mul ..
  have h : (m:ℝ)*n = ((m.gcd n:ℝ)*(gap n m:ℝ)) * ((m.gcd n:ℝ)*(gap m n:ℝ)) := by
    exact_mod_cast (congrArg₂ (· * ·) he (gap_mul m n)).symm
  have hg := Nat.gcd_pos_of_pos_left n hm
  have hp := gap_pos n hm
  have hq := gap_pos m hn
  rw [gcdKernel,h,mul_mul_mul_comm,sqrt_mul (by positivity),sqrt_mul_self (Nat.cast_nonneg _),
    sqrt_mul (Nat.cast_nonneg _)]
  field_simp

theorem delta_comm (m n : ℕ) : delta m n = delta n m := Nat.add_comm ..

end
end
end ConductorCutoffs.Resonator
