module

public import ConductorCutoffs.SignSelection
public import ConductorCutoffs.SignDuality
public import ConductorCutoffs.ExamplesForm

/-! # Full rectangles and a fixed class on the coprime moduli -/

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
open Cube
variable {R : ℕ → ℕ → ℕ → ℝ} {β : ℕ → ℝ} {ω τ : Sample}
variable {ζ : ℝ}
variable {α : ℕ → ℝ}
variable {J : Finset ℕ} {u₁ v₁ : ℕ → ℝ} {w₁ W₁ : ℝ} {p' : ℝ}
variable {wgt Z Y₁ : ℕ → ℝ} {a₁ a₂ : ℝ}
variable {p₀ : ℝ}
open FreeNumerator.Conduct
variable {C : ℝ} {z : FreeNumerator.Conduct.Data} {U : Region}

def IntegralLength (X : ℝ) := ∃ k : ℕ, X = k

theorem IntegralLength.square (h : IntegralLength X) : IntegralLength (X^2) := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨k^2,by push_cast;rfl⟩

theorem IntegralLength.card (h : IntegralLength X) : ((box X).card:ℝ) = X := by
  obtain ⟨k,rfl⟩ := h
  rw [box,Nat.card_Ioc,two_mul,← Nat.cast_add,Nat.floor_natCast,Nat.floor_natCast,
    Nat.add_sub_cancel]

def representative (a : ℤ) (q : ℕ) :=
  if q.Coprime a.natAbs then (a:ZMod q).val else 1

theorem representative_cast [NeZero q] (ha : q.Coprime a.natAbs) :
    (a:ZMod q) = ↑(representative a q) := by
  rw [representative,ite_eq_left ha,ZMod.natCast_zmod_val]

def datum (a : ℤ) (α β : ℕ → ℝ) : FreeNumerator.Conduct.Data :=
  ⟨fun _ i ↦ α i,fun i ↦ β i,representative a⟩

def Normalized (X : ℝ) (α : ℕ → ℝ) := ∑ i ∈ box X, α i ^2 ≤ X

theorem normalized (hX : IntegralLength X) (hα : ∀ i ∈ box X, |α i| ≤ 1) : Normalized X α := by
  have hh (i : ℕ) (hi : i ∈ box X) : α i ^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hα i hi) 2
  exact (sum_le_sum hh).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_one,hX.card])

theorem Normalized.norm (h : Normalized X α) :
    FreeNumerator.l2 (box X) (fun n ↦ (α n:ℂ)) ≤ √X := by
  simp only [FreeNumerator.l2,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact sqrt_le_sqrt h

theorem datum_ok (a : ℤ) (Q : ℝ) (hα : Normalized M α) (hβ : Normalized N β) :
    (datum a α β).Ok M N Q := by
  refine ⟨fun q hq ↦ ?_,hβ.norm,fun _ _ ↦ hα.norm⟩
  let : NeZero q := ⟨(pos_box hq).ne'⟩
  change (representative a q).Coprime q
  by_cases ha : q.Coprime a.natAbs
  · rw [← ZMod.isUnit_iff_coprime,← representative_cast ha]
    exact unit_int ha
  rw [representative,ite_eq_right ha]
  exact Nat.coprime_one_left _

theorem pairing_data [NeZero q] (hM : 0 ≤ b.M) (ha : q.Coprime b.a.natAbs) (α β : ℕ → ℝ) :
    discrepancy (datum b.a α β) (Examples.full b.M b.N) (exp y) (exp y) q =
      pairing b q α β := by
  rw [Examples.discrepancy_full hM]
  simp only [Examples.form,datum,pairing,kernel_cast (Int.cast_natCast _),
    kernel_cast (representative_cast ha)]

theorem signal_eq [NeZero q] (hM : 0 ≤ b.M) (ha : q.Coprime b.a.natAbs) (α β : ℕ → ℝ) (Q : ℝ) :
    signal b Q α β q = √b.M * sizeAt Q (b.M*b.N)
      (discrepancy (datum b.a α β) (Examples.full b.M b.N) (exp y) (exp y)) q := by
  rw [signal,stretch,sizeAt,pairing_data hM ha]
  ring

theorem Frame.params (h : Frame P θ κ c b) (R : Range b T Q) :
    Parameters (b.M*b.N) b.M b.N Q (exp y) (exp y) := by
  have hv := one_le_exp_iff.mpr h.yp.le
  exact ⟨rfl,hv.trans h.middle,hv.trans h.N_large,R.low,R.high,hv,hv⟩

end
end
end ConductorCutoffs.Signs
