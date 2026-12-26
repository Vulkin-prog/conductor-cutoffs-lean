module

public import ConductorCutoffs.TilePool

/-! # The selection weight reproduces the means of all tile tests -/

namespace ConductorCutoffs.Cells
open Real Finset Filter MeasureTheory Primes Profiles
open scoped ENNReal NNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} {P : Classes ι} {ν ξ : Profile ι} {y B ε δ η α θ : ℝ} {m n p : ℕ}
variable {t : Finset Cell} {k l : ι × Cell} {f : ι × Cell → ℝ}
open Resonator
variable [Fintype ι]

def target (ν : Profile ι) (t : Finset Cell) (α : ℝ) (f : ι × Cell → ℝ) :=
  α * ∑ k ∈ tiles t, amount ν k * f k

def reward (P : Classes ι) (ν : Profile ι) (t : Finset Cell) (α : ℝ) :=
  √α * ∑ k ∈ tiles t, 2 * √(amount ν k * input P k)

theorem Mesh.aggregate (h : Mesh B δ t) (P : Classes ι) {x : ℝ}
    (a : ℝ → ℕ → ℝ) (f : ι × Cell → ℝ) (d : ℝ → ℝ)
    (hx : x = ∑ k ∈ tiles t, input P k * f k)
    (ha : ∀ y, 1 < y → ∀ k ∈ tiles t, ∀ p ∈ pr P y k, a y p / d y = 1/(p:ℝ) * f k) :
    Tendsto (fun y ↦ (∑ p ∈ pool P t y, a y p) / d y) atTop (𝓝 x) := by
  let bill (z : ℝ) (k : ι × Cell) := (∑ p ∈ pr P z k, 1/(p:ℝ)) * f k
  rw [hx]
  have hl : Tendsto (fun y ↦ ∑ k ∈ tiles t, bill y k) atTop
      (𝓝 (∑ k ∈ tiles t, input P k * f k)) :=
    tendsto_finsetSum _ fun k _ ↦
      ((P.density k.1).window_lim k.2.one k.2.strict.le).mul_const (f k)
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 1] with y hy
  rw [pool,sum_div,sum_biUnion (h.apart P hy)]
  refine sum_congr rfl fun k hk ↦ ?_
  unfold bill
  rw [sum_mul]
  exact sum_congr rfl fun p hp ↦ (ha y hy k hk p hp).symm

theorem Mesh.means (h : Mesh B δ t) (P : Classes ι) (ν : Profile ι) (ha : 0 ≤ α)
    (f : ι × Cell → ℝ) :
    Tendsto (fun y ↦ mean (pool P t y) (amp P ν t α y) (label P t y f) / S y^2)
      atTop (𝓝 (target ν t α f)) := by
  refine h.aggregate P (fun y p ↦ amp P ν t α y p ^ 2 * label P t y f p)
    (fun k ↦ level P ν α k ^ 2 * f k) (fun y ↦ S y^2) ?_ ?_
  · rw [target,Finset.mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have hi := input_pos P k
    rw [level,sq_sqrt (div_nonneg (mul_nonneg ha (amount_nn ..)) hi.le)]
    field_simp
  intro y hy k hk p hp
  have hs := S_pos hy
  rw [amp,h.label_eq hy hk hp,h.label_eq hy hk hp,div_pow,sq_sqrt (by positivity)]
  have hpp := (rpow_pos_of_pos (zero_lt_one.trans hy) k.2.a).trans
    ((mem_window (zero_lt_one.trans hy)).mp hp).1
  field_simp

theorem Mesh.gains (h : Mesh B δ t) (P : Classes ι) (ν : Profile ι) (ha : 0 ≤ α) :
    Tendsto (fun y ↦ total (pool P t y) (amp P ν t α y) / S y)
      atTop (𝓝 (reward P ν t α)) := by
  refine h.aggregate P (fun y ↦ Resonator.gain (amp P ν t α y)) (fun k ↦ 2*level P ν α k) S ?_ ?_
  · rw [reward,Finset.mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have hi := input_pos P k
    have hu := amount_nn ν k
    rw [level,sqrt_div (mul_nonneg ha hu),sqrt_mul ha,sqrt_mul hu]
    have hs := sqrt_pos_of_pos hi
    field_simp
    rw [sq_sqrt hi.le]
  intro y hy k hk p hp
  have hs := S_pos hy
  have hpp := (rpow_pos_of_pos (zero_lt_one.trans hy) k.2.a).trans
    ((mem_window (zero_lt_one.trans hy)).mp hp).1
  rw [Resonator.gain,amp,h.label_eq hy hk hp,← mul_div_assoc,div_div _ (√(p:ℝ)) (√(p:ℝ)),
    mul_self_sqrt hpp.le]
  field_simp

theorem Mesh.sizes (h : Mesh B δ t) (P : Classes ι) (ν : Profile ι) (ha : 0 ≤ α) :
    Tendsto (fun y ↦ size (pool P t y) (amp P ν t α y) / S y^2)
      atTop (𝓝 (target ν t α 1)) := by
  apply (h.means P ν ha 1).congr'
  filter_upwards [eventually_gt_atTop 1] with y hy
  unfold mean size
  congr 1
  refine sum_congr rfl fun p hp ↦ ?_
  obtain ⟨k,hk,hp⟩ := mem_biUnion.mp hp
  rw [h.label_eq hy hk hp,Pi.one_apply,mul_one]

theorem Mesh.count_target (h : Mesh B δ t) (ν : Profile ι)
    (ha' : α ≤ 1) : target ν t α 1 ≤ Profiles.mass ν := by
  rw [target,tiles,sum_product]
  simp only [Pi.one_apply,mul_one,amount]
  refine le_trans (mul_le_of_le_one_left (sum_nonneg fun _ _ ↦ sum_nonneg
    fun _ _ ↦ measureReal_nonneg) ha') ?_
  exact sum_le_sum fun j _ ↦ h.mass (ν j)

theorem Mesh.reward_lower (h : Mesh B δ t) (P : Classes ι) (hi : InBudget ν) (α : ℝ) :
    √α * truncated ν P.b B ≤ reward P ν t α := by
  rw [reward,tiles,sum_product]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦
    h.gain (hi.1 j) (P.pos j)) (sqrt_nonneg _)

theorem Mesh.data (h : Mesh B δ t) (P : Classes ι) (hi : InBudget ν)
    (ha : 0 ≤ α) (ha' : α ≤ 1) {r : ℝ} (hr : r < √α * truncated ν P.b B) :
    ∃ K L, 0 < K ∧ r < L ∧ ∀ᶠ y : ℝ in atTop,
      Data P y B (height P ν t α) K L (pool P t y) (amp P ν t α y) := by
  obtain ⟨L,hl,hr'⟩ := exists_between (hr.trans_le (h.reward_lower P hi α))
  have hs : target ν t α 1 < 2 := (h.count_target ν ha').trans_lt
    (lt_of_le_of_lt (Transition.mass_upper hi) (by norm_num))
  let K := |reward P ν t α|+1
  have hk : reward P ν t α < K := (le_abs_self _).trans_lt (lt_add_one _)
  refine ⟨K,L,show 0 < |reward P ν t α|+1 by positivity,hl,?_⟩
  filter_upwards [eventually_gt_atTop 1,(h.sizes P ν ha).eventually (gt_mem_nhds hs),
    (h.gains P ν ha).eventually (gt_mem_nhds hk),
    (h.gains P ν ha).eventually (lt_mem_nhds hr')] with y hy h₀ h₁ h₂
  have hp := S_pos hy
  exact ⟨h.window P ν α hy,((div_lt_iff₀ (sq_pos_of_pos hp)).mp h₀).le,
    ((lt_div_iff₀ hp).mp h₂).le,((div_lt_iff₀ hp).mp h₁).le⟩

end
end
end ConductorCutoffs.Cells
