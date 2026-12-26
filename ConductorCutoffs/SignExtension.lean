module

public import ConductorCutoffs.SignAnchor

/-! # Retaining the original open set while completing the modulus -/

namespace ConductorCutoffs.Signs
open Real Finset Filter ArithmeticFunction PrimeVariance
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {d e f g j k l m n p q r x z : ℕ} {a : ℤ} {X Y M N V Q D : ℝ}
open FreeNumerator Resonator Primes
variable {F G : ℕ → ℝ} {y B θ σ η K c A r' : ℝ} {s : Finset ℕ} {γ : ℕ → ℝ}
variable {ι : Type*} {P : Classes ι}
variable {L T : Finset ℕ} {u v w δ ε ρ κ : ℝ} {a₀ : ℕ}
variable {b : System y} {ξ : ℝ}
open Profiles hiding gap
open Cells
variable {O : Set (Profile ι)} {J : ℕ → Prop} {i t u₁ w₁ : ℕ} {C : ℝ}

theorem mass_tail [Fintype ι] (hg : 0 < g) (ht : 0 < t) (ht' : (t:ℝ) ≤ y)
    (hl : l.Prime) (hr : r.Prime) (hs : Clean P a (g*l*t*r)) :
    mass (emp P y (g*l*t*r)) ≤ ((omega g:ℝ)+2)/S y^2 := by
  have he : Euler.large (g*l*t*r) y ⊆ (g*l*r).primeFactors := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    have hu := Nat.mul_pos hg hl.pos
    simp only [Nat.primeFactors_mul (Nat.mul_pos hu ht).ne' hr.ne_zero,
      Nat.primeFactors_mul hu.ne' ht.ne',mem_union] at h₁
    rw [Nat.primeFactors_mul hu.ne' hr.ne_zero,mem_union]
    rcases h₁ with (h|h)|h
    · exact Or.inl h
    · exact False.elim (h₂.not_ge ((Nat.cast_le.mpr (Nat.le_of_dvd ht
        (Nat.dvd_of_mem_primeFactors h))).trans ht'))
    · exact Or.inr h
  have hh : omega (g*l*r) ≤ omega g + 2 := by
    have h₁ := omega_mul_le hg hl.pos
    have h₂ := omega_mul_le (Nat.mul_pos hg hl.pos) hr.pos
    rw [omega_prime hl] at h₁
    rw [omega_prime hr] at h₂
    omega
  rw [mass_emp P hs.ad]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hc : ((Euler.large (g*l*t*r) y).card:ℝ) ≤ (omega g:ℝ)+2 := by
    exact_mod_cast (card_le_card he).trans hh
  refine le_trans ?_ hc
  rw [← mul_one ((Euler.large (g*l*t*r) y).card:ℝ),← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun p hp ↦ by
    have hu := (mem_filter.mp hp).1
    rw [Nat.factorization_eq_one_of_squarefree hs.sf (Nat.prime_of_mem_primeFactors hu)
      (Nat.dvd_of_mem_primeFactors hu),Nat.cast_one]

def family (P : Classes ι) (a : ℤ) (y Q : ℝ) (J : ℕ → Prop) (O : Set (Profile ι)) :=
  Transition.selected P y Q (fun q ↦ J q ∧ q.Coprime a.natAbs) O

def carriers (T : Finset ℕ) (p l d e : ℕ) := T.filter fun q ↦ p ∣ q ∧ l*d ∣ q ∧ l*e ∣ q

theorem Frame.complete [Fintype ι] (h : Frame P θ κ c b) (hd : d ∈ b.s) (he : e ∈ b.s)
    (hl : l ∈ b.L) (hn : near y b.σ η d e) (hw : Stable P y (2*η) O d)
    (hη : 2 / S y^2 ≤ η) (hQ : 0 < Q) (hx : 2*Q ≤ exp (4*y))
    (ht : 0 < t) (ht' : (t:ℝ) ≤ y) (hp : p ∣ t) (hr : r.Prime)
    (hc : Clean P b.a (base d e l*t*r)) (hj : J (base d e l*t*r))
    (hq : base d e l*t*r ∈ box Q) :
    base d e l*t*r ∈ carriers (family P b.a y Q J O) p l d e := by
  have hh := (h.clean hd).pos
  have hu : l*d ∣ base d e l ∧ l*e ∣ base d e l := by
    rw [base_eq hh]
    exact ⟨Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_left ..),Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_right ..)⟩
  have hk : base d e l ∣ base d e l*t*r :=
    (dvd_mul_right ..).trans (dvd_mul_right ..)
  refine mem_filter.mpr ⟨Transition.mem_selected.mpr
    ⟨⟨hq,hc.ad⟩,⟨hj,hc.cop⟩,?_⟩,dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp _) _,
    hu.1.trans hk,hu.2.trans hk⟩
  have h₀ := budget_emp P hc.pos hc.ad h.hy ((le_box hQ.le hq).trans hx)
  rw [base,mul_assoc d,mul_assoc d] at hc h₀ ⊢
  have hc' := hc.down (dvd_mul_left ..)
  refine hw _ hc'.pos hc'.ad h₀ ?_
  have h₁ := mass_tail (gap_pos d (h.clean he).pos) ht ht' (h.supply l hl).1 hr hc'
  have h₃ := (div_le_iff₀ (sq_pos_of_pos (S_pos h.hy))).mpr hn.2
  rw [add_div] at h₁
  linarith

theorem Frame.kernel_weight (h : Frame P θ κ c b) (hd : d ∈ b.s) (he : e ∈ b.s)
    (hl : l ∈ b.L) : (base d e l:ℝ)*gcdKernel d e ≤ exp y := by
  have h₁ := (h.clean hd).pos
  have h₂ := (h.clean he).pos
  have hh : 0 < (d:ℝ)*e := by positivity
  have hc : (d.lcm e:ℝ) * (d.gcd e:ℝ) = (d:ℝ)*e := by
    rw [mul_comm]
    exact_mod_cast Nat.gcd_mul_lcm d e
  have hz : (base d e l:ℝ)*gcdKernel d e = (l:ℝ)*√((d:ℝ)*e) := by
    rw [base_eq h₁,gcdKernel,Nat.cast_mul,← mul_div_assoc,mul_assoc,hc,
      div_eq_iff (sqrt_pos_of_pos hh).ne',mul_assoc,← sq,sq_sqrt hh.le]
  rw [hz]
  apply le_of_sq_le_sq _ (exp_pos y).le
  rw [mul_pow,sq_sqrt hh.le,show (l:ℝ)^2 * (d*e) = ((l*d:ℕ):ℝ)*((l*e:ℕ):ℝ) by
    push_cast; ring,sq]
  exact mul_le_mul (h.range hl hd).2 (h.range hl he).2 (by positivity) (exp_pos y).le

end
end
end ConductorCutoffs.Signs
