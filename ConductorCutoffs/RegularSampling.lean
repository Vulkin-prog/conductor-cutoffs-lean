module

public import ConductorCutoffs.RegularIntegrals

/-! # Sampling a continuous function on each logarithmic cell -/

namespace ConductorCutoffs.Cells
open Real Finset Filter MeasureTheory Primes Profiles
open scoped ENNReal NNReal Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} {P : Classes ι} {ν ξ : Profile ι} {y B ε δ η α θ : ℝ} {m n p : ℕ}
variable {t : Finset Cell} {k l : ι × Cell} {f : ι × Cell → ℝ}
open Resonator
variable {L : Finset (Probe ι)} {ρ r : ℝ} {a : Finset ℕ}
variable {G F : ι × Cell → ℝ → ℝ} {w : ι → ℝ → ℝ}
variable [Fintype ι]

def marker (P : Classes ι) (t : Finset Cell) (F : ι × Cell → ℝ → ℝ) (y : ℝ) (p : ℕ) :=
  label P t y (fun k ↦ F k (point y p)) p

def mark (P : Classes ι) (t : Finset Cell) (y : ℝ) (w : ι → ℝ → ℝ) :=
  marker P t (fun k ↦ w k.1) y

def recipe (P : Classes ι) (t : Finset Cell) (G : ι × Cell → ℝ → ℝ) (y : ℝ) (p : ℕ) :=
  marker P t (tune P G) y p * S y / √(p:ℝ)

theorem Mesh.marker_eq (h : Mesh B δ t) (hy : 1 < y) (hk : k ∈ tiles t)
    (hp : p ∈ pr P y k) (F : ι × Cell → ℝ → ℝ) :
    marker P t F y p = F k (point y p) := h.label_eq hy hk hp _

theorem Mesh.aggregate_cont (h : Mesh B δ t) (P : Classes ι) (a : ℝ → ℕ → ℝ)
    (F : ι × Cell → ℝ → ℝ) (d : ℝ → ℝ)
    (hc : ∀ k ∈ tiles t, ContinuousOn (F k) (Set.Icc k.2.a k.2.b))
    (ha : ∀ y, 1 < y → ∀ k ∈ tiles t, ∀ p ∈ pr P y k, a y p / d y = F k (point y p)/p) :
    Tendsto (fun y ↦ (∑ p ∈ pool P t y, a y p) / d y) atTop (𝓝 (limitValue P t F)) := by
  let bill (z : ℝ) (k : ι × Cell) := sample (P.primes k.1) z k.2.a k.2.b (F k)
  have hl : Tendsto (fun y ↦ ∑ k ∈ tiles t, bill y k) atTop (𝓝 (limitValue P t F)) :=
    tendsto_finsetSum _ fun k hk ↦ (P.density k.1).sample_limit (P.pos _).le
      k.2.one k.2.strict.le (hc k hk)
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 1] with y hy
  rw [pool,sum_div,sum_biUnion (h.apart P hy)]
  exact sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ (ha y hy k hk p hp).symm

theorem Regular.means (h : Regular ν B δ t G) (P : Classes ι)
    (hw : ∀ j, Integrable (fun x ↦ w j (u x)) (ν j : Measure Ray))
    (hc : ∀ j, Continuous (w j)) :
    Tendsto (fun y ↦ mean (pool P t y) (recipe P t G y) (mark P t y w) / S y^2)
      atTop (𝓝 (Cells.readings ν w)) := by
  rw [h.readings P hw]
  refine h.toMesh.aggregate_cont P (fun y p ↦ recipe P t G y p ^ 2 * mark P t y w p)
    (squareTest P G w) (fun y ↦ S y^2) ?_ ?_
  · exact fun k hk ↦ ((h.tune_cont P (mem_tiles.mp hk)).pow 2).mul (hc k.1).continuousOn
  intro y hy k hk p hp
  have hs := S_pos hy
  rw [recipe,mark,h.toMesh.marker_eq hy hk hp,h.toMesh.marker_eq hy hk hp,div_pow,
    sq_sqrt (by positivity),squareTest]
  have hpp := (rpow_pos_of_pos (zero_lt_one.trans hy) k.2.a).trans
    ((mem_window (zero_lt_one.trans hy)).mp hp).1
  field_simp

theorem Regular.gains (h : Regular ν B δ t G) (P : Classes ι) (hi : InBudget ν) :
    Tendsto (fun y ↦ total (pool P t y) (recipe P t G y) / S y)
      atTop (𝓝 (magnitude P.b ν)) := by
  rw [h.reward P hi]
  refine h.toMesh.aggregate_cont P (fun y ↦ gain (recipe P t G y))
    (fun k x ↦ 2*tune P G k x) S ?_ ?_
  · exact fun _ hk ↦ continuousOn_const.mul (h.tune_cont P (mem_tiles.mp hk))
  intro y hy k hk p hp
  have hs := S_pos hy
  have hpp := (rpow_pos_of_pos (zero_lt_one.trans hy) k.2.a).trans
    ((mem_window (zero_lt_one.trans hy)).mp hp).1
  rw [gain,recipe,h.toMesh.marker_eq hy hk hp,← mul_div_assoc,div_div _ (√(p:ℝ)) (√(p:ℝ)),
    mul_self_sqrt hpp.le]
  field_simp

end
end
end ConductorCutoffs.Cells
