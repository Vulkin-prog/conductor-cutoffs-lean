module

public import ConductorCutoffs.SignMaximum
public import ConductorCutoffs.EmpiricalProbes
public import ConductorCutoffs.TransitionCover

/-! # Admissible squarefree common multiples for a close pair -/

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

structure Clean (P : Classes ι) (a : ℤ) (n : ℕ) : Prop where
  sf : Squarefree n
  ad : P.admissible n
  cop : n.Coprime a.natAbs

theorem Clean.pos (h : Clean P a n) : 0 < n := Nat.pos_of_ne_zero h.sf.ne_zero

theorem Clean.mul (h : Clean P a m) (g : Clean P a n) (hc : m.Coprime n) :
    Clean P a (m*n) :=
  ⟨Nat.squarefree_mul_iff.mpr ⟨hc,h.sf,g.sf⟩,h.ad.mul g.ad h.pos g.pos,h.cop.mul_left g.cop⟩

theorem Clean.down (h : Clean P a n) (hd : m ∣ n) : Clean P a m :=
  ⟨h.sf.squarefree_of_dvd hd,fun p hp ↦ h.ad p (Nat.primeFactors_mono hd h.sf.ne_zero hp),
    h.cop.of_dvd_left hd⟩

theorem Clean.gap_coprime (g : Clean P a e) (hd : 0 < d) : d.Coprime (gap d e) := by
  have he : (d.gcd e).Coprime (gap d e) :=
    (Nat.squarefree_mul_iff.mp (by rw [gap_mul]; exact g.sf)).1
  have hf : (gap e d).Coprime (gap d e) := by
    rw [gap,Nat.gcd_comm]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left e hd)
  have hh := he.mul_left hf
  rwa [Nat.gcd_comm d e,gap_mul] at hh

def base (d e l : ℕ) := d*(gap d e*l)

theorem base_eq (hd : 0 < d) (l e : ℕ) : base d e l = l*d.lcm e := by
  have hh : d * gap d e = d.lcm e := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left e hd)
    rw [mul_left_comm,gap_mul,Nat.gcd_mul_lcm]
  rw [base,← mul_assoc,hh,mul_comm]

theorem Frame.clean (h : Frame P θ κ c b) (hd : d ∈ b.s) : Clean P b.a d :=
  ⟨(h.quadratic.good d hd).sf,h.admissible d hd,(h.quadratic.good d hd).unit⟩

theorem Frame.clean_base (h : Frame P θ κ c b) (hd : d ∈ b.s) (he : e ∈ b.s)
    (hl : l ∈ b.L) : Clean P b.a (base d e l) := by
  have h₁ := h.clean hd
  have h₂ := h.clean he
  have h₃ : Clean P b.a l := ⟨(h.good hl).sf,(h.supply l hl).2.1,(h.good hl).unit⟩
  have h₄ := h₂.down (gap_dvd d e)
  exact h₁.mul (h₄.mul h₃ ((h.sep e he l hl).of_dvd_left (gap_dvd ..)))
    ((h₂.gap_coprime h₁.pos).mul_right (h.sep d hd l hl))

theorem Frame.rough_base (h : Frame P θ κ c b) (hd : d ∈ b.s) (he : e ∈ b.s)
    (hl : l ∈ b.L) : Rough y (base d e l) := by
  have h₁ := (h.clean hd).pos
  have h₂ := (h.clean he).pos
  have h₃ := (h.supply l hl).1
  exact (h.rough d hd).mul (((h.rough e he).down h₂ (gap_dvd d e)).mul
    (Rough.prime h₃ (h.big hl)) (gap_pos _ h₂) h₃.pos) h₁ (Nat.mul_pos (gap_pos _ h₂) h₃.pos)

theorem Frame.base_upper (h : Frame P θ κ c b) (hd : d ∈ b.s)
    (hl : l ∈ b.L) (hn : near y b.σ η d e) :
    (base d e l:ℝ) ≤ exp ((1+b.σ)*y) := by
  rw [base,show d*(gap d e*l) = l*d*gap d e by ring,Nat.cast_mul,add_mul,one_mul,exp_add]
  exact mul_le_mul (h.range hl hd).2 hn.1 (Nat.cast_nonneg _) (exp_pos y).le

theorem Frame.extra_coprime (h : Frame P θ κ c b)
    (hd : d ∈ b.s) (he : e ∈ b.s) (hl : l ∈ b.L)
    (hs : ∀ n ∈ b.s, ∀ p ∈ n.primeFactors, (p:ℝ) ≤ y^B)
    (hp : p.Prime) (hu : y^B < p) (hn : p ≠ l) : (base d e l).Coprime p := by
  have h₁ := large_coprime hp hu (hs d hd) (h.clean hd).pos
  have h₂ := large_coprime hp hu (hs e he) (h.clean he).pos
  have h₃ := (hp.coprime_iff_not_dvd.mpr (mt (Nat.prime_dvd_prime_iff_eq hp
    (h.supply l hl).1).mp hn)).symm
  exact h₁.mul_left ((h₂.of_dvd_left (gap_dvd ..)).mul_left h₃)

end
end
end ConductorCutoffs.Signs
