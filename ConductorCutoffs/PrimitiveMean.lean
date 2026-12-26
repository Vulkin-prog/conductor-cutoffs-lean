module

public import ConductorCutoffs.ConductorInner
public import ConductorCutoffs.CycleIntervals

/-! # The complete term in (RR), including nonunit multipliers -/

namespace ConductorCutoffs.Signs
open Real Finset Filter ArithmeticFunction PrimeVariance
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {d e f g j k l m n p q r x z : ℕ} {a : ℤ} {X Y M N V Q D : ℝ}
open FreeNumerator
variable {F G : ℕ → ℝ}

def joint (a : ℤ) (q r f m n : ℕ) :=
  if n.Coprime q then R a r (m*n)*R a f (m*n) else 0

def target (q r f : ℕ) := if r = f then ((q.totient:ℝ)/q)*phi f else 0

theorem cop_lcm (n q f : ℕ) :
    n.Coprime (q.lcm f) ↔ n.Coprime q ∧ n.Coprime f :=
  ⟨fun h ↦ ⟨h.of_dvd_right (Nat.dvd_lcm_left ..),h.of_dvd_right (Nat.dvd_lcm_right ..)⟩,
    fun h ↦ (h.1.mul_right h.2).of_dvd_right (Nat.lcm_dvd_mul ..)⟩

theorem cop_cycle (q : ℕ) (h : Cycle q F) :
    Cycle q (fun n ↦ if n.Coprime q then F n else 0) := by
  intro i j he
  have hh : i.Coprime q ↔ j.Coprime q := by
    rw [← ZMod.isUnit_iff_coprime,he,ZMod.isUnit_iff_coprime]
  simp only [hh,h he]

theorem joint_zero (a : ℤ) (q r : ℕ) (hm : ¬m.Coprime f) (n : ℕ) :
    joint a q r f m n = 0 := by
  have he : ¬(m*n).Coprime f := fun h ↦ hm (Nat.coprime_mul_iff_left.mp h).1
  simp [joint,R,he]

theorem joint_rewrite (a : ℤ) (r f n : ℕ) (hm : m.Coprime q) :
    joint a q r f m n =
      if (m*n).Coprime (q.lcm f) then R a r (m*n)*R a f (m*n) else 0 := by
  by_cases hn : (m*n).Coprime f
  · have he : (m*n).Coprime (q.lcm f) ↔ n.Coprime q := by
      rw [cop_lcm,and_iff_left hn,Nat.coprime_mul_iff_left,and_iff_right hm]
    simp only [joint,he]
  · simp only [joint,cop_lcm,hn,and_false,ite_false,R,mul_zero,ite_self]

theorem joint_avg (hq : 0 < q) (hf : 0 < f) (hr : r ∣ q)
    (ha : q.Coprime a.natAbs) (hb : f.Coprime a.natAbs) (hm : m.Coprime q) :
    avg (q.lcm f) (joint a q r f m) = target q r f := by
  by_cases h : m.Coprime f
  · have hp := Nat.lcm_pos hq hf
    let : NeZero (q.lcm f) := ⟨hp.ne'⟩
    have hu := (cop_lcm m q f).mpr ⟨hm,h⟩
    have hc := ((cop_lcm a.natAbs q f).mpr ⟨ha.symm,hb.symm⟩).symm
    have ht := hr.trans (Nat.dvd_lcm_left q f)
    have hv := Nat.dvd_lcm_right q f
    have he := cop_cycle _ (((R_cycle a r).up ht).mul ((R_cycle a f).up hv))
    rw [show joint a q r f m = _ from funext (fun n ↦ joint_rewrite a r f n hm),
      he.avg_scale hp hu,avg,conductor_inner hc ht hv,target]
    split
    next hx => subst r;rw [Nat.lcm_eq_left hr,div_mul_eq_mul_div]
    next => rw [zero_div]
  have hh : r ≠ f := by
    rintro rfl
    exact h (hm.of_dvd_right hr)
  simp [avg,joint_zero _ _ _ h,target,hh]

theorem Cycle.same_mean (ht : Cycle d F) (hd : d ∣ e) (he : 0 < e) :
    avg e F = avg d F := by
  have hp := Nat.pos_of_dvd_of_pos hd he
  obtain ⟨k,rfl⟩ := hd
  rw [Nat.mul_comm] at *
  have hk : 0 < k := Nat.pos_of_mul_pos_right he
  have hr := ht.runs hp 0 k
  simp only [zero_add] at hr
  rw [avg,avg,hr,Nat.cast_mul,mul_div_mul_left _ _ (by positivity)]

end
end
end ConductorCutoffs.Signs
