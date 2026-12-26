module

public import ConductorCutoffs.PrimitiveResponse
public import FreeNumerator.Fractions

/-! # Dilation, products and complete averages of real periodic functions -/

namespace ConductorCutoffs.Signs
open Real Finset Filter ArithmeticFunction PrimeVariance
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {d e f g h j k l m n p q r x z : ℕ} {a : ℤ} {X Y M N V Q D : ℝ}
open FreeNumerator
variable {F G : ℕ → ℝ}

def Cycle (d : ℕ) (F : ℕ → ℝ) :=
  ∀ ⦃m n : ℕ⦄, (m:ZMod d) = n → F m = F n

def avg (d : ℕ) (F : ℕ → ℝ) := (∑ n ∈ range d, F n) / d

theorem Cycle.up (hf : Cycle d F) (hd : d ∣ e) : Cycle e F := by
  intro m n hm
  exact hf ((ZMod.natCast_eq_natCast_iff ..).mpr
    (((ZMod.natCast_eq_natCast_iff ..).mp hm).of_dvd hd))

theorem Cycle.mul (hf : Cycle d F) (hg : Cycle d G) : Cycle d (fun m ↦ F m*G m) :=
  fun _ _ h ↦ congrArg₂ (· * ·) (hf h) (hg h)

theorem Cycle.abs (hf : Cycle d F) : Cycle d (fun m ↦ |F m|) :=
  fun _ _ h ↦ congrArg _ (hf h)

theorem Cycle.scale (hf : Cycle d F) (m : ℕ) : Cycle d (fun n ↦ F (m*n)) := by
  intro n k h
  exact hf (by push_cast;rw [h])

theorem Cycle.square (hf : Cycle d F) : Cycle d (fun n ↦ F n ^ 2) :=
  fun _ _ h ↦ congrArg (· ^ 2) (hf h)

theorem R_cycle (a : ℤ) (d : ℕ) : Cycle d (R a d) := by
  intro m n h
  have he : m.Coprime d ↔ n.Coprime d := by rw [← ZMod.isUnit_iff_coprime,h,ZMod.isUnit_iff_coprime]
  rw [R_divisors,R_divisors]
  by_cases hm : m.Coprime d
  · rw [ite_eq_left hm,ite_eq_left (he.mp hm)]
    refine sum_congr rfl fun j hj ↦ ?_
    have hh := (ZMod.natCast_eq_natCast_iff ..).mpr
      (((ZMod.natCast_eq_natCast_iff ..).mp h).of_dvd (Nat.dvd_of_mem_divisors hj))
    simp only [hh]
  rw [ite_eq_right hm,ite_eq_right (mt he.mpr hm)]

theorem U_cycle (a : ℤ) (d : ℕ) : Cycle d (U a d) :=
  fun _ _ h ↦ congrArg (· / √(phi d)) (R_cycle a d h)

theorem Cycle.avg_scale (hf : Cycle d F) (hd : 0 < d) (hm : m.Coprime d) :
    avg d (fun n ↦ F (m*n)) = avg d F := by
  let : NeZero d := ⟨hd.ne'⟩
  let w := ((ZMod.isUnit_iff_coprime _ _).mpr hm).unit
  rw [avg,avg,← FreeNumerator.sum_val,← FreeNumerator.sum_val]
  congr 1
  refine Eq.trans ?_ (Equiv.sum_comp (Units.mulLeft w) (fun u ↦ F u.val))
  refine sum_congr rfl fun i _ ↦ hf ?_
  rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  exact congrArg (· * i) (IsUnit.unit_spec _).symm

theorem Cycle.avg_mul (hf : Cycle d F) (hg : Cycle e G)
    (hd : 0 < d) (he : 0 < e) (hc : d.Coprime e) :
    avg (d*e) (fun n ↦ F n*G n) = avg d F * avg e G := by
  let : NeZero d := ⟨hd.ne'⟩
  let : NeZero e := ⟨he.ne'⟩
  rw [avg,avg,avg,div_mul_div_comm,Nat.cast_mul,← FreeNumerator.sum_val,← FreeNumerator.sum_val,← FreeNumerator.sum_val]
  congr 1
  let f (z : ZMod d × ZMod e) := F z.1.val * G z.2.val
  have h : (∑ z, f z) = (∑ u : ZMod d, F u.val) * (∑ v : ZMod e, G v.val) := by
    rw [Fintype.sum_prod_type,sum_mul]
    simp only [f,mul_sum]
  refine Eq.trans ?_ ((Equiv.sum_comp (ZMod.chineseRemainder hc).toEquiv f).trans h)
  refine sum_congr rfl fun i _ ↦ congrArg₂ (· * ·) (hf ?_) (hg ?_)
  · change _ = (((ZMod.chineseRemainder hc i).1.val):ZMod d)
    rw [ZMod.natCast_zmod_val]
    have h' := congrArg (fun z ↦ (ZMod.chineseRemainder hc z).1) (ZMod.natCast_zmod_val i)
    simp only [map_natCast,Prod.fst_natCast] at h'
    exact h'
  change _ = (((ZMod.chineseRemainder hc i).2.val):ZMod e)
  rw [ZMod.natCast_zmod_val]
  have h' := congrArg (fun z ↦ (ZMod.chineseRemainder hc z).2) (ZMod.natCast_zmod_val i)
  simp only [map_natCast,Prod.snd_natCast] at h'
  exact h'

end
end
end ConductorCutoffs.Signs
