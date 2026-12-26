module

public import ConductorCutoffs.PrimitiveBlocks

/-! # Exact cancellation for the unrestricted first variable -/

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

theorem low_character [NeZero q] (ha : q.Coprime a.natAbs) (hn : n.Coprime q)
    (V : ℝ) (m : ℕ) :
    (∑ χ : DC q with (χ.conductor:ℝ) ≤ V, unitTerm a (m*n) χ) =
      (if m.Coprime q then (1:ℂ) else 0)*principal a (low q V) m n := by
  by_cases hm : m.Coprime q
  · have hu := hm.mul_left hn
    rw [ite_eq_left hm,one_mul]
    refine Eq.trans ?_ (sum_congr rfl fun r h ↦ (lifted_sum ha hu (low_dvd h)).symm)
    rw [sum_blocks]
    refine sum_congr (filter_congr fun χ _ ↦ ?_) fun _ _ ↦ rfl
    rw [mem_low,and_iff_right (Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne _⟩)]
  have he : ¬(m*n).Coprime q := fun h ↦ hm (Nat.coprime_mul_iff_left.mp h).1
  simp only [unitTerm_zero _ he,sum_const_zero,ite_eq_right hm,zero_mul]

theorem low_additive [NeZero q] (hn : n.Coprime q) (a : ℤ) (V : ℝ) (m : ℕ) :
    denKernel q a V m n =
      (if (a:ZMod q) = ↑(m*n) then 1 else 0) -
        (∑ d ∈ low q V, additiveSide q a m d n) / (q:ℂ) := by
  have hp := NeZero.pos q
  have hs := sum_filter_add_sum_filter_not q.divisors (fun d ↦ V < (d:ℝ))
    (addBlock q (offset q a m n))
  simp only [not_lt,add_above hp,add_cumulative hp (dvd_refl q),offset_dvd hn (dvd_refl q)] at hs
  rw [denKernel,ite_eq_left hn,eq_sub_iff_add_eq,← add_div]
  unfold low additiveSide
  rw [hs]
  split <;> simp [hp.ne']

def cancelled (a : ℤ) (q f m : ℕ) (V : ℝ) :=
  (∑ n ∈ Finset.range (q.lcm f), kernel q a V V m n * (R a f (m*n):ℂ)) / ((q.lcm f:ℕ):ℂ)

theorem cancellation_split [NeZero q] (hf : 0 < f) (ha : q.Coprime a.natAbs)
    (hb : f.Coprime a.natAbs) (hv : V/2 < f) (ht : (f:ℝ) ≤ V) (m : ℕ) :
    cancelled a q f m V =
      ((q:ℂ)⁻¹ * (if f ∣ q ∧ m.Coprime f then (f:ℂ)/f.totient * ↑(target q f f) else 0)) -
      ((q.totient:ℂ)⁻¹ * (if m.Coprime q then (1:ℂ) else 0)) *
        (if f ∈ low q V ∧ m.Coprime f then (target q f f:ℂ) else 0) := by
  have hh : cancelled a q f m V = corr a q f m (fun n ↦ kernel q a V V m n) := by
    refine congrArg (· / ((q.lcm f:ℕ):ℂ)) (sum_congr rfl fun n _ ↦ ?_)
    by_cases hn : n.Coprime q
    · rw [ite_eq_left hn,mul_comm]
    rw [ite_eq_right hn,kernel_zero ha hn,zero_mul]
  have he (n : ℕ) (hn : n.Coprime q) :
      kernel q a V V m n = ((q:ℂ)⁻¹ * (∑ d ∈ low q V, additiveSide q a m d n)) -
        ((q.totient:ℂ)⁻¹ * (if m.Coprime q then (1:ℂ) else 0)) * principal a (low q V) m n := by
    rw [kernel,condKernel,low_character ha hn,low_additive hn]
    ring
  rw [hh,corr_congr he,corr_sub,corr_mul,corr_mul,corr_sum,
    corr_principal (NeZero.pos _) hf _ (fun _ h ↦ low_dvd h) ha hb]
  exact congrArg (fun z ↦ (q:ℂ)⁻¹*z-_) (contribution_low hf ha hb hv ht m)

def unitFlag (q m : ℕ) := if m.Coprime q then (1:ℝ) else 0

def contrast (q f m : ℕ) :=
  if f ∣ q then phi f / q *
    ((q.totient:ℝ)*f/(q*f.totient:ℝ)*unitFlag f m - unitFlag q m) else 0

/-- Equation (m-cancel). When f divides q, the unit indicator at q
already includes the unit indicator at f. -/
theorem m_cancel [NeZero q] (hf : 0 < f) (ha : q.Coprime a.natAbs)
    (hb : f.Coprime a.natAbs) (hv : V/2 < f) (ht : (f:ℝ) ≤ V) (m : ℕ) :
    cancelled a q f m V = (contrast q f m:ℂ) := by
  have hp := NeZero.pos q
  have h₁ := Nat.totient_pos.mpr hp
  have h₂ := Nat.totient_pos.mpr hf
  have he : f ∈ low q V ↔ f ∣ q := by rw [mem_low,Nat.mem_divisors,and_iff_left ht,
    and_iff_left hp.ne']
  rw [cancellation_split hf ha hb hv ht,contrast]
  simp only [he,target,ite_true,unitFlag]
  by_cases hd : f ∣ q
  · rw [ite_eq_left hd]
    by_cases hm : m.Coprime q
    · have h' := hm.of_dvd_right hd
      simp only [ite_eq_left hm,ite_eq_left h',ite_eq_left (And.intro hd h')]
      push_cast
      field_simp
    by_cases hh : m.Coprime f
    · simp only [ite_eq_right hm,ite_eq_left hh,ite_eq_left (And.intro hd hh)]
      push_cast
      field_simp
    simp [hm,hh]
  simp [hd]

theorem units_period (q : ℕ) : Cycle q (unitFlag q) :=
  cop_cycle _ (fun _ _ _ ↦ rfl : Cycle q (fun _ ↦ 1))

theorem units_average (q : ℕ) : avg q (unitFlag q) = (q.totient:ℝ)/q := by
  rw [avg,Nat.totient_eq_card_coprime]
  unfold unitFlag
  rw [sum_boole]
  congr 3
  exact filter_congr fun m _ ↦ Nat.coprime_comm

theorem contrast_avg (hq : 0 < q) (f : ℕ) : avg q (contrast q f) = 0 := by
  by_cases hd : f ∣ q
  · have hf := Nat.pos_of_dvd_of_pos hd hq
    have hh := Nat.totient_pos.mpr hf
    let r := (q.totient:ℝ)*f/(q*f.totient:ℝ)
    have he : avg q (contrast q f) = phi f/q*(r*avg q (unitFlag f)-avg q (unitFlag q)) := by
      simp only [avg,contrast,ite_eq_left hd,r,← mul_sum,sum_sub_distrib]
      ring
    rw [he,(units_period f).same_mean hd hq,units_average,units_average]
    have hv : r*((f.totient:ℝ)/f) = (q.totient:ℝ)/q := by unfold r;field_simp
    rw [hv,sub_self,mul_zero]
  simp [avg,contrast,hd]

theorem cancellation [NeZero q] (hf : 0 < f) (ha : q.Coprime a.natAbs)
    (hb : f.Coprime a.natAbs) (hv : V/2 < f) (ht : (f:ℝ) ≤ V) :
    (∑ m ∈ Finset.range q, cancelled a q f m V) / (q:ℂ) = 0 := by
  simpa only [m_cancel hf ha hb hv ht,avg,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_zero,Complex.ofReal_natCast] using congrArg Complex.ofReal (contrast_avg (NeZero.pos q) f)

end
end
end ConductorCutoffs.Signs
