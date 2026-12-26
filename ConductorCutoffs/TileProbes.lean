module

public import ConductorCutoffs.TileBounds

/-! # From signed additive tests to a weak neighborhood of the original profile -/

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
variable [Fintype ι]

theorem Probe.target_sample (c : Probe ι) (ν : Profile ι) (α : ℝ) (t : Finset Cell) :
    target ν t α c.sample = α*c.simple ν t := by
  rw [target,tiles,sum_product,sum_eq_single c.j]
  · simp [amount,sample,simple]
  · exact fun j _ hj ↦ by simp [sample,hj]
  simp

theorem Probe.test_error (c : Probe ι) (hc : c ∈ L)
    (ht : Mesh B δ t) (hg : Gentle t L ε) (he : 0 ≤ ε)
    (hy : 1 < y) (hn : n ∈ support (pool P t y)) :
    |test (c.localValue P y) n - test (label P t y c.sample) n| ≤ omega n * ε := by
  rw [test,test,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (sum_le_sum (g := fun _ ↦ ε) ?_) (by simp [omega])
  intro p hp
  have hw := ht.window P (fun _ ↦ 0) 0 hy
  obtain ⟨k,hk,h'⟩ := mem_biUnion.mp (hw.sub hn hp)
  rw [ht.label_eq hy hk h',sample,localValue]
  have hpr := ((mem_window (zero_lt_one.trans hy)).mp h').2.2
  split_ifs with hp' hj hj
  · have H := point_mem hy h'
    have hh : u (ray (point y p)) = point y p := max_eq_right (k.2.one.trans H.1.le)
    exact hg c hc k.2 (mem_tiles.mp hk) _ (H.1.le.trans_eq hh.symm) (hh.trans_le H.2)
  · exact False.elim (Set.disjoint_left.mp (P.disjoint hj) hpr hp')
  · exact False.elim (hp' (hj ▸ hpr))
  simpa using he

theorem Probe.sampling_error (c : Probe ι) (hc : c ∈ L)
    (ht : Mesh B δ t) (hg : Gentle t L ε) (he : 0 ≤ ε)
    (hb : 0 < B) (hB : 1/B ≤ ε) (hi : InBudget ν)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (ha₀ : 1-α ≤ ε) :
    |target ν t α c.sample - c.eval ν| ≤ 3*ε := by
  have hm := Transition.mass_upper hi
  have h₀ : (ν c.j : Measure Ray).real Set.univ ≤ 1 :=
    (single_le_sum (f := fun j ↦ (ν j : Measure Ray).real Set.univ)
      (fun _ _ ↦ measureReal_nonneg) (mem_univ c.j)).trans hm
  have h₁ := (div_le_div_of_nonneg_right ((moment_le_first ν c.j).trans hi.2) hb.le).trans hB
  have h₂ := (c.simple_error ht hg hc he hb (hi.1 c.j)).trans
    (add_le_add (mul_le_of_le_one_right he h₀) h₁)
  rw [target_sample,show α*c.simple ν t - c.eval ν =
    (α-1)*c.eval ν - α*(c.eval ν-c.simple ν t) by ring]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr ha'),abs_of_nonneg ha]
  exact (add_le_add ((mul_le_of_le_one_right (by linarith : 0 ≤ -(α-1))
      ((c.le_mass ν).trans hm)).trans (by linarith : -(α-1) ≤ ε))
    ((mul_le_of_le_one_left (abs_nonneg _) ha').trans h₂)).trans (by linarith)

theorem Controlled.approx (H : Controlled P ν t L y B α ρ n)
    (ht : Mesh B δ t) (hg : Gentle t L ε) (he : 0 ≤ ε) (he' : 2*ε ≤ 1) (hr : ρ ≤ ε)
    (hb : 0 < B) (hB : 1/B ≤ ε) (hi : InBudget ν)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (ha₀ : 1-α ≤ ε)
    (hy : 1 < y) (hn : n ∈ support (pool P t y)) :
    ∀ c ∈ L, |c.eval (emp P y n) - c.eval ν| ≤ 7*ε := by
  intro c hc
  have hw := ht.window P ν α hy
  have hh := H c.sample (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hc)))
  have hs := c.sampling_error hc ht hg he hb hB hi ha ha' ha₀
  have hp := sq_pos_of_pos (S_pos hy)
  have hc' : (omega n:ℝ) ≤ 2*S y^2 :=
    (H.count ht ha' hy hn).trans (mul_le_mul_of_nonneg_right
      (by linarith [Transition.mass_upper hi]) hp.le)
  have h₀ : |c.eval (emp P y n) - test (label P t y c.sample) n / S y^2| ≤ 2*ε := by
    rw [c.window_eval hw hn,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact (c.test_error hc ht hg he hy hn).trans
      ((mul_le_mul_of_nonneg_right hc' he).trans_eq (by ring))
  exact (abs_sub_le _ (test (label P t y c.sample) n / S y^2) _).trans
    ((add_le_add h₀ ((abs_sub_le _ (target ν t α c.sample) _).trans
      (add_le_add hh hs))).trans (by linarith))

end
end
end ConductorCutoffs.Cells
