module

public import ConductorCutoffs.SignFactors

/-! # Fixing the mandatory prime and arranging either Möbius sign -/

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

structure Anchor (P : Classes ι) (a : ℤ) (p j : ℕ) : Prop where
  left : p.Prime
  right : j.Prime
  product : Clean P a (p*j)

theorem clean_large (hp : p.Prime) (ha : P.admissible p) (hz : a ≠ 0)
    (hu : (a.natAbs:ℝ) < p) : Clean P a p := by
  refine ⟨hp.squarefree,ha,hp.coprime_iff_not_dvd.mpr fun h ↦ hu.not_ge ?_⟩
  exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hz) h

theorem anchors [Nonempty ι] (P : Classes ι) (ha : a ≠ 0) : ∃ p j : ℕ, Anchor P a p j := by
  obtain ⟨p,hp,hp',hu⟩ := P.large a.natAbs
  obtain ⟨j,hj,hj',hv⟩ := P.large p
  have hn : p ≠ j := by exact_mod_cast hv.ne
  have hc := hp.coprime_iff_not_dvd.mpr (mt (Nat.prime_dvd_prime_iff_eq hp hj).mp hn)
  exact ⟨p,j,hp,hj,(clean_large hp hp' ha hu).mul (clean_large hj hj' ha (hu.trans hv)) hc⟩

theorem Anchor.extend (h : Anchor P a p j) (hu : ((p*j:ℕ):ℝ) ≤ y)
    (ha : (a.natAbs:ℝ) ≤ y) (hz : a ≠ 0)
    (hn : Clean P a n) (hr : Rough y n) (hJ : SignChoice J) :
    ∃ t : ℕ, 0 < t ∧ t ≤ p*j ∧ p ∣ t ∧
      ∀ r : ℕ, r.Prime → P.admissible r → y < r → n.Coprime r →
        Clean P a (n*t*r) ∧ J (n*t*r) := by
  have hc := small_coprime h.product.pos hu hr hn.pos
  have h₀ := hn.mul (h.product.down (dvd_mul_right ..)) (hc.of_dvd_right (dvd_mul_right ..))
  obtain ⟨z,he,h'⟩ := hJ
  obtain ⟨k,hk,hz'⟩ := Primes.switch he (abs_moebius_eq_one_of_squarefree h₀.sf) h.right
  have hd : k ∣ j := hk.elim (fun h ↦ h.symm ▸ one_dvd _) dvd_of_eq
  have hk' := h.product.down (Nat.mul_dvd_mul_left p hd)
  have ht := Nat.le_of_dvd h.product.pos (Nat.mul_dvd_mul_left p hd)
  have hh : ((p*k:ℕ):ℝ) ≤ y := (Nat.cast_le.mpr ht).trans hu
  refine ⟨p*k,hk'.pos,ht,dvd_mul_right ..,fun r hpr had hr' hnc ↦ ?_⟩
  have hc' := (small_coprime hk'.pos hh (Rough.prime hpr hr') hpr.pos).symm
  have hh' := (hn.mul hk' (hc.of_dvd_right (Nat.mul_dvd_mul_left p hd))).mul
    (clean_large hpr had hz (ha.trans_lt hr')) (hnc.mul_left hc')
  refine ⟨hh',h' _ hh'.sf ?_⟩
  have hck : (n*p).Coprime k := (hc.of_dvd_right (hd.trans (dvd_mul_left ..))).mul_left
    (Nat.squarefree_mul_iff.mp hk'.sf).1
  rw [isMultiplicative_moebius.map_mul_of_coprime (hnc.mul_left hc'),← mul_assoc n p k,
    isMultiplicative_moebius.map_mul_of_coprime hck,moebius_apply_prime hpr,mul_assoc,hz']

end
end
end ConductorCutoffs.Signs
