module

public import ConductorCutoffs.Height
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases

/-! # Multiplicative uniqueness for all positive powers shifted by one, degree at least two -/

namespace ConductorCutoffs.ShiftedPowers
open Real
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

def together (x y : ℕ) := x < 2*y ∧ y < 2*x

def shift (k : ℕ) := if k = 2 then 1 else 0
def val (k x : ℕ) := x^k + 1

variable {k x y u v : ℕ}

theorem together.symm (h : together x y) : together y x := ⟨h.2,h.1⟩

theorem together.sq (h : together x y) : x ≤ y^2 := by
  have he := h.1
  by_cases hh : y ≤ 1
  · interval_cases y <;> norm_num at *; omega
  · nlinarith

theorem step (u : ℕ) (hk : 3 ≤ k) :
    u^k + 3*u^(k-1) < (u+1)^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num; nlinarith [Nat.zero_le u]
  | succ k hk ih =>
    rw [Nat.add_sub_cancel,pow_succ (u+1),pow_succ u k]
    have he : u^(k-1)*u = u^k := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    have hl := Nat.mul_lt_mul_of_pos_right ih (by omega : 0 < u+1)
    refine lt_of_le_of_lt ?_ hl
    have hu := Nat.zero_le (u^(k-1))
    have ht := Nat.zero_le (u^k)
    nlinarith

theorem side (h : together x y) (hk : 3 ≤ k) : x^k ≤ (x*y)^(k-1) := by
  have hy : 1 ≤ y := by have := h.1; omega
  have he := h.sq.trans (Nat.pow_le_pow_right hy (show 2 ≤ k-1 by omega))
  rw [mul_pow]
  calc
    _ = x^(k-1)*x := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    _ ≤ _ := Nat.mul_le_mul_left _ he

/-- The product determines the integer xy with a degree-dependent shift. -/
theorem squeeze (h : together x y) (hk : 2 ≤ k) :
    (x*y+shift k)^k ≤ val k x * val k y ∧
      val k x * val k y < (x*y+shift k+1)^k := by
  rcases hk.eq_or_lt with he|hl
  · subst k
    simp only [shift,ite_true,val]
    have hx := h.1
    have hy := h.2
    have ha := Nat.mul_le_mul_left x hx.le
    have hb := Nat.mul_le_mul_left y hy.le
    constructor <;> nlinarith [sq_nonneg ((x:ℤ)-y)]
  have he : shift k = 0 := ite_eq_right (by omega)
  rw [he,add_zero,val,val]
  constructor
  · rw [mul_pow]
    exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  · have hp : 1 ≤ x*y := Nat.mul_pos (by have := h.2; omega) (by have := h.1; omega)
    have ht : 1 ≤ (x*y)^(k-1) := one_le_pow₀ hp
    refine lt_of_le_of_lt ?_ (step (x*y) hl)
    rw [mul_pow _ _ k]
    nlinarith [side h hl,side h.symm hl,show (y*x)^(k-1) = (x*y)^(k-1) by rw [mul_comm]]

theorem recovered (hk : 2 ≤ k) (h : together x y) (h' : together u v)
    (he : val k x * val k y = val k u * val k v) : x*y = u*v := by
  have lef {x y u v : ℕ} (a : together x y) (b : together u v)
      (e : val k x * val k y = val k u * val k v) : x*y ≤ u*v := by
    have hl := (squeeze a hk).1.trans_lt (e ▸ (squeeze b hk).2)
    exact le_of_not_gt fun hu ↦ hl.not_ge (Nat.pow_le_pow_left (by omega) _)
  exact le_antisymm (lef h h' he) (lef h' h he.symm)

/-- Multiplicative uniqueness up to exchanging the two entries. -/
theorem unordered (hk : 2 ≤ k) (h : together x y) (h' : together u v)
    (he : val k x * val k y = val k u * val k v) :
    (val k x = val k u ∧ val k y = val k v) ∨
    (val k x = val k v ∧ val k y = val k u) := by
  have hp := congrArg (· ^ k) (recovered hk h h' he)
  simp only [mul_pow] at hp
  have hs : val k x + val k y = val k u + val k v := by
    unfold val at *
    nlinarith
  let a := (val k x:ℤ)
  let b := (val k y:ℤ)
  let c := (val k u:ℤ)
  let d := (val k v:ℤ)
  have hc : a*b = c*d := by unfold a b c d; exact_mod_cast he
  have ht : a+b = c+d := by unfold a b c d; exact_mod_cast hs
  have hz : (a-c)*(a-d) = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with h₁|h₂
  · have hh : val k x = val k u := by exact_mod_cast (sub_eq_zero.mp h₁ : (val k x:ℤ) = val k u)
    exact Or.inl ⟨hh,by omega⟩
  · have hh : val k x = val k v := by exact_mod_cast (sub_eq_zero.mp h₂ : (val k x:ℤ) = val k v)
    exact Or.inr ⟨hh,by omega⟩

theorem input_close (hk : 2 ≤ k) (hy : 0 < y)
    (h : val k x < 2*val k y) : x < 2*y := by
  by_contra! hne
  have hh := Nat.pow_le_pow_left hne k
  rw [mul_pow] at hh
  have h2 : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
  have ht : 1 ≤ y^k := one_le_pow₀ hy
  unfold val at h
  nlinarith [Nat.mul_le_mul_right (y^k) h2]

end
end
end ConductorCutoffs.ShiftedPowers
