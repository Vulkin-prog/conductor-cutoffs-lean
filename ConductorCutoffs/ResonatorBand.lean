module

public import ConductorCutoffs.ResonatorRemote

/-! # Parity and a short multiplicative interval at polynomial cost -/

namespace ConductorCutoffs.Resonator
open Real Finset Filter Primes
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {s a b : Finset ℕ} {m n p : ℕ} {R : ℕ → ℝ} {y z : ℝ}
variable {η B C σ θ t A D ε : ℝ}

def step := log (4/3)

def index (n : ℕ) := (⌊log (n:ℝ) / step⌋₊, omega n % 2)

def band (k : ℕ × ℕ) := exp (k.1 * step)

def keys (y : ℝ) := range (⌊y / step⌋₊+1) ×ˢ range 2

def loss (y : ℝ) := ((1/step+1)*y*2)^2

theorem step_pos : 0 < step := log_pos (by norm_num)

theorem loss_pos (hy : 0 < y) : 0 < loss y := by
  have := step_pos
  unfold loss
  positivity

theorem index_mem (hn : 0 < n) (hu : (n:ℝ) ≤ exp y) : index n ∈ keys y := by
  have hh := (log_le_iff_le_exp (by positivity)).mpr hu
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    (Nat.floor_mono (div_le_div_of_nonneg_right hh step_pos.le))),
    mem_range.mpr (Nat.mod_lt _ (by decide))⟩

theorem keys_nonempty (y : ℝ) : (keys y).Nonempty :=
  ⟨(0,0),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by decide)⟩⟩

theorem keys_cost (hy : 1 < y) : ((keys y).card:ℝ)^2 ≤ loss y := by
  have ht := step_pos
  rw [loss,keys,card_product,card_range,card_range]
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  have he := Nat.floor_le (show 0 ≤ y/step by have := zero_lt_one.trans hy; positivity)
  rw [div_eq_mul_inv] at he
  rw [one_div,div_eq_mul_inv]
  linarith

theorem band_bounds (hn : 0 < n) :
    1 ≤ band (index n) ∧ band (index n) ≤ n ∧ (n:ℝ) < 4*band (index n)/3 := by
  have hl := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have ht := step_pos
  have hh := (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg hl ht.le))
  have hu := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (log (n:ℝ)/step))
  have hp := (Nat.cast_pos (α := ℝ)).mpr hn
  unfold band index
  refine ⟨one_le_exp_iff.mpr (by positivity),(le_log_iff_exp_le hp).mp hh,?_⟩
  have h := (log_lt_iff_lt_exp hp).mp hu
  rw [add_mul,one_mul,exp_add,show exp step = 4/3 from exp_log (by norm_num)] at h
  dsimp
  linarith

structure Slice (a : Finset ℕ) (D : ℝ) : Prop where
  lower : 1 ≤ D
  range : ∀ n ∈ a, D ≤ n ∧ (n:ℝ) < 4*D/3
  parity : ∀ m ∈ a, ∀ n ∈ a, omega m % 2 = omega n % 2

theorem partition (hy : 1 < y) (hs : ∀ n ∈ s, 0 < n ∧ (n:ℝ) ≤ exp y)
    (x : ℕ → ℝ) (hx : 0 < Gram.form s x) :
    ∃ a : Finset ℕ, ∃ D : ℝ, a ⊆ s ∧ a.Nonempty ∧ Slice a D ∧
      Gram.form s x ≤ loss y * Gram.form a x := by
  have hr : Gram.Range s ⌊exp y⌋₊ :=
    fun n hn ↦ ⟨(hs n hn).1,Nat.le_floor (hs n hn).2⟩
  obtain ⟨k,_,hk⟩ := Gram.partition_lower hr
    (fun n hn ↦ index_mem (hs n hn).1 (hs n hn).2) (keys_nonempty y) x
  let a := s.filter (fun n ↦ index n = k)
  have ha : a ⊆ s := filter_subset _ _
  have hn : a.Nonempty := by
    by_contra! h
    change Gram.form s x ≤ _ * Gram.form a x at hk
    simp [h,Gram.form,Gram.bilinear] at hk
    exact hx.not_ge hk
  refine ⟨a,band k,ha,hn,⟨one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg _) step_pos.le),
    ?_,?_⟩,hk.trans (mul_le_mul_of_nonneg_right (keys_cost hy)
      (Gram.form_nn (hr.subset ha) x))⟩
  · intro n h
    rw [← (mem_filter.mp h).2]
    exact (band_bounds (hs _ (ha h)).1).2
  · intro m hm n hn
    exact congrArg Prod.snd ((mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm)

end
end
end ConductorCutoffs.Resonator
