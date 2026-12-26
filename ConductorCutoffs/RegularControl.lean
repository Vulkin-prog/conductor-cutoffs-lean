module

public import ConductorCutoffs.RegularTests

/-! # Simultaneous concentration around the original profile -/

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

def group (P : Classes ι) (t : Finset Cell) (L : Finset (Probe ι)) (G : ι × Cell → ℝ → ℝ)
    (y B ρ : ℝ) :=
  retained (pool P t y) (recipe P t G y) (signedTests P t L y B) (ρ*S y^2)

def accurate (P : Classes ι) (ν : Profile ι) (t : Finset Cell) (L : Finset (Probe ι))
    (y B ρ : ℝ) (n : ℕ) :=
  ∀ w ∈ required B L, |test (mark P t y w) n / S y^2 - Cells.readings ν w| ≤ 2*ρ

theorem Regular.accuracy (h : Regular ν B δ t G) (P : Classes ι) (L : Finset (Probe ι))
    (hi : InBudget ν) (hb : 0 < B) (hr : 0 < ρ) :
    ∀ᶠ y : ℝ in atTop, ∀ n ∈ group P t L G y B ρ, accurate P ν t L y B ρ n := by
  have hh (w : ι → ℝ → ℝ) (hw : w ∈ required B L) : ∀ᶠ y : ℝ in atTop,
      |mean (pool P t y) (recipe P t G y) (mark P t y w) / S y^2 - Cells.readings ν w| < ρ := by
    have H := test_properties hw hb hi.1
    have ht := h.means P (w := w) (fun j ↦ (H j).2.1) (fun j ↦ (H j).1)
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp ht ρ hr)
  filter_upwards [eventually_gt_atTop 1,(eventually_all_finset _).mpr hh]
    with y hy H n hn w hw
  have hs := sq_pos_of_pos (S_pos hy)
  have he := (mem_filter.mp hn).2
  have hm := mem_image_of_mem (mark P t y) hw
  have hp := he _ (mem_union_left _ hm)
  have hq := he _ (mem_union_right _ (mem_image_of_mem (fun f ↦ -f) hm))
  have hl := div_lt_div_of_pos_right hp hs
  have hu := div_lt_div_of_pos_right hq hs
  have h₀ := abs_lt.mp (H w hw)
  simp only [test,mean,Pi.neg_apply,mul_neg,sum_neg_distrib,add_div,neg_div,
    mul_div_cancel_right₀ _ hs.ne'] at hl hu h₀ ⊢
  exact abs_le.mpr ⟨by linarith, by linarith⟩


theorem Mesh.test_one (h : Mesh B δ t) (hy : 1 < y)
    (hn : n ∈ support (pool P t y)) :
    test (mark P t y 1) n = omega n := by
  have hw := h.window P (fun _ ↦ 0) 0 hy
  refine (sum_congr rfl (g := fun _ ↦ (1:ℝ)) ?_).trans (by simp [omega])
  intro p hp
  obtain ⟨k,hk,h'⟩ := mem_biUnion.mp (hw.sub hn hp)
  rw [mark,h.marker_eq hy hk h']
  rfl

theorem Mesh.test_log (h : Mesh B δ t) (hy : 1 < y)
    (hn : n ∈ support (pool P t y)) :
    test (mark P t y (tiltTest B)) n = log (n:ℝ)/log y/B := by
  have hw := h.window P (fun _ ↦ 0) 0 hy
  rw [test,← Euler.log_factorization (hw.pos hn),Finset.sum_div,Finset.sum_div]
  refine sum_congr rfl fun p hp ↦ ?_
  obtain ⟨k,hk,h'⟩ := mem_biUnion.mp (hw.sub hn hp)
  rw [mark,h.marker_eq hy hk h',Nat.factorization_eq_one_of_squarefree (hw.sq hn)
    (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp),Nat.cast_one,one_mul]
  rfl

theorem Mesh.test_probe (h : Mesh B δ t) (hy : 1 < y)
    (hn : n ∈ support (pool P t y)) (c : Probe ι) :
    test (mark P t y c.read) n / S y^2 = c.eval (emp P y n) := by
  have hw := h.window P (fun _ ↦ 0) 0 hy
  rw [c.window_eval hw hn]
  congr 1
  refine sum_congr rfl fun p hp ↦ ?_
  obtain ⟨k,hk,h'⟩ := mem_biUnion.mp (hw.sub hn hp)
  rw [mark,h.marker_eq hy hk h',Probe.read,Probe.localValue]
  have hpr := ((mem_window (zero_lt_one.trans hy)).mp h').2.2
  split_ifs with hj hp' hp'
  · rfl
  · exact False.elim (hp' (hj ▸ hpr))
  · exact False.elim (Set.disjoint_left.mp (P.disjoint hj) hpr hp')
  rfl

end
end
end ConductorCutoffs.Cells
