module

public import ConductorCutoffs.AdditiveBlocks
public import PrimeVariance.Character
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Character sums over all conductors dividing e -/

namespace ConductorCutoffs
open Finset PrimeVariance DirichletCharacter
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {q e b : ℕ} {c : ℤ}

def unitTerm (c : ℤ) (b : ℕ) (χ : DC q) := conj (χ c) * χ b

theorem unit_sum [NeZero q] (hc : IsUnit (c : ZMod q)) (b : ℕ) :
    ∑ χ : DC q, unitTerm c b χ =
      if (c : ZMod q) = b then (q.totient : ℂ) else 0 := by
  simpa only [unitTerm, char_inv _ _ hc] using
    sum_char_inv_mul_char_eq ℂ hc (b:ZMod q)

theorem conductor_image [NeZero q] (he : e ∣ q) :
    (univ : Finset (DC e)).image (changeLevel he) =
      (univ : Finset (DC q)).filter (fun χ ↦ χ.conductor ∣ e) := by
  ext χ
  rw [mem_image,mem_filter, and_iff_right (mem_univ _),
    ← mem_conductorSet_iff_conductor_dvd χ he]
  constructor
  · rintro ⟨ψ,_,rfl⟩
    exact ⟨he,ψ,rfl⟩
  · rintro ⟨_,ψ,hψ⟩
    exact ⟨ψ,mem_univ _,hψ.symm⟩

theorem unitTerm_inflate (hc : IsUnit (c : ZMod q)) (hb : b.Coprime q)
    (he : e ∣ q) (ψ : DC e) :
    unitTerm c b (changeLevel he ψ) = unitTerm c b ψ := by
  have hu := (ZMod.isUnit_iff_coprime b q).mpr hb
  have h1 := changeLevel_eq_cast_of_dvd ψ he hc.unit
  have h2 := changeLevel_eq_cast_of_dvd ψ he hu.unit
  rw [IsUnit.unit_spec, ZMod.cast_intCast he] at h1
  rw [IsUnit.unit_spec, ZMod.cast_natCast he] at h2
  rw [unitTerm,unitTerm,h1,h2]

theorem conductor_sum [NeZero q] (hc : IsUnit (c : ZMod q)) (hb : b.Coprime q)
    (he : e ∣ q) :
    ∑ χ : DC q with χ.conductor ∣ e, unitTerm c b χ =
      if (c : ZMod e) = b then (e.totient : ℂ) else 0 := by
  have hu := hc.map (ZMod.castHom he (ZMod e))
  rw [map_intCast] at hu
  let : NeZero e := ⟨(Nat.pos_of_dvd_of_pos he (NeZero.pos q)).ne'⟩
  rw [← conductor_image he,sum_image (changeLevel_injective he).injOn,← unit_sum hu]
  exact sum_congr rfl fun _ _ ↦ unitTerm_inflate hc hb he _

/-- Character-side expansion at one denominator d, before dividing by φ(q). -/
def lawBlock (q : ℕ) (c : ℤ) (b d : ℕ) :=
  ∑ χ : DC q, (PrimeLaw.atom q χ.conductor d : ℂ) * unitTerm c b χ

def density (q e : ℕ) := ∏ p ∈ q.primeFactors \ e.primeFactors, (1 - (p:ℝ)⁻¹)

theorem law_cumulative [NeZero q] (hc : IsUnit (c : ZMod q)) (hb : b.Coprime q)
    (he : e ∣ q) :
    ∑ d ∈ e.divisors, lawBlock q c b d =
      (density q e : ℂ) * (if (c : ZMod e) = b then (e.totient:ℂ) else 0) := by
  have he0 := Nat.pos_of_dvd_of_pos he (NeZero.pos q)
  unfold lawBlock
  rw [sum_comm,← conductor_sum hc hb he,sum_filter,mul_sum]
  refine sum_congr rfl fun χ _ ↦ ?_
  rw [← sum_mul,← Complex.ofReal_sum,PrimeLaw.atom_sum he0,
    PrimeLaw.cumulative_eq (Nat.pos_of_ne_zero χ.conductor_ne_zero) he0]
  by_cases hh : χ.conductor ∣ e <;> simp [hh,density]

theorem law_exact [NeZero q] (hc : IsUnit (c : ZMod q)) {m n : ℕ} (hmn : (m*n).Coprime q)
    (d : ℕ) (hd : d ∣ q) :
    addBlock q (offset q c m n) d / (q:ℂ) = lawBlock q c (m*n) d / (q.totient:ℂ) := by
  have hq := NeZero.pos q
  have hn := (Nat.coprime_mul_iff_left.mp hmn).2
  refine divisor_profile hq (a := fun e ↦ addBlock q (offset q c m n) e / (q:ℂ))
    (b := fun e ↦ lawBlock q c (m*n) e / (q.totient:ℂ)) ?_ d hd
  intro e he
  rw [← sum_div,← sum_div, add_cumulative hq he, law_cumulative hc hmn he]
  simp only [offset_dvd hn he]
  split
  · have hφ := Nat.totient_pos.mpr hq
    rw [div_eq_div_iff (by positivity) (by positivity)]
    unfold density
    exact_mod_cast (PrimeLaw.ratio_identity hq he).symm
  · simp

end
end
end ConductorCutoffs
