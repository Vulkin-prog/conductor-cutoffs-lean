module

public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-! # Prime classes with a prescribed counting asymptotic -/

namespace ConductorCutoffs.Primes
open MeasureTheory Real Filter Finset
open scoped ENNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

def initial (P : Set ℕ) (x : ℝ) := (Icc 0 ⌊x⌋₊).filter (· ∈ P)

def between (P : Set ℕ) (A B : ℝ) := (Ioc ⌊A⌋₊ ⌊B⌋₊).filter (· ∈ P)

def count (P : Set ℕ) (x : ℝ) := ((initial P x).card : ℝ)

def ratio (P : Set ℕ) (x : ℝ) := count P x * log x / x

/-- The counting hypothesis (density) of §2. -/
def Density (P : Set ℕ) (b : ℝ) := Tendsto (ratio P) atTop (𝓝 b)

structure Classes (ι : Type*) where
  primes : ι → Set ℕ
  b : ι → ℝ
  pos : ∀ j, 0 < b j
  prime : ∀ j p, p ∈ primes j → p.Prime
  disjoint : Pairwise (fun i j ↦ Disjoint (primes i) (primes j))
  density : ∀ j, Density (primes j) (b j)

variable {ι : Type*} {P : Set ℕ} {p q : ℕ} {x y b A B C : ℝ}

theorem mem_between (ha : 0 ≤ A) (hb : 0 ≤ B) :
    p ∈ between P A B ↔ A < p ∧ (p:ℝ) ≤ B ∧ p ∈ P := by
  simp only [between,mem_filter,mem_Ioc,Nat.floor_lt ha,Nat.le_floor_iff hb,and_assoc]

theorem mem_initial (hx : 0 ≤ x) :
    p ∈ initial P x ↔ (p:ℝ) ≤ x ∧ p ∈ P := by
  simp only [initial,mem_filter,mem_Icc,Nat.zero_le,true_and,Nat.le_floor_iff hx]

theorem between_split (h : A ≤ B) (h' : B ≤ C) :
    between P A B ∪ between P B C = between P A C := by
  ext n
  have ha := Nat.floor_mono h
  have hb := Nat.floor_mono h'
  simp only [between,mem_union,mem_filter,mem_Ioc]
  grind

theorem between_disjoint : Disjoint (between P A B) (between P B C) := by
  refine disjoint_left.mpr fun _ hp hq ↦ ?_
  exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp hp).1).2) (mem_Ioc.mp (mem_filter.mp hq).1).1

theorem count_sum (P : Set ℕ) (x : ℝ) :
    (∑ p ∈ Icc 0 ⌊x⌋₊, if p ∈ P then (1:ℝ) else 0) = count P x := by
  simp only [← sum_filter,count,initial,sum_const,nsmul_eq_mul,mul_one]

theorem all_density : Density {p : ℕ | p.Prime} 1 := by
  have hi : ∀ᶠ x : ℝ in atTop, x/log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact (div_pos (zero_lt_one.trans hx) (log_pos hx)).ne'
  have H := (Asymptotics.isEquivalent_iff_tendsto_one hi).mp Nat.isEquivalent_primeCounting
  refine H.congr fun x ↦ ?_
  have he : initial {p : ℕ | p.Prime} x = Nat.primesLE ⌊x⌋₊ := by
    rw [initial,Nat.primesLE_eq_filter_Icc_zero]
    ext n
    simp
  rw [Pi.div_apply,ratio,count,he,Nat.primesLE_card_eq_primeCounting,div_div_eq_mul_div]

/-- Ordinary primes use Mathlib's PNT, with no counting hypothesis. -/
def all : Classes Unit where
  primes _ := {p | p.Prime}
  b _ := 1
  pos _ := one_pos
  prime _ _ h := h
  disjoint := fun _ _ h ↦ False.elim (h (Subsingleton.elim ..))
  density _ := all_density

theorem Density.endpoint (hd : Density P b) :
    Tendsto (fun x ↦ count P x / x) atTop (𝓝 0) := by
  refine (Tendsto.div_atTop hd tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hp := log_pos hx
  have := zero_lt_one.trans hx
  rw [ratio]
  field_simp

theorem count_nonneg (P : Set ℕ) (x : ℝ) : 0 ≤ count P x := Nat.cast_nonneg _

end
end
end ConductorCutoffs.Primes
