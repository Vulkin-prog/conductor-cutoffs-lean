module

public import ConductorCutoffs.RegularControl

/-! # Size and neighborhood conditions with a fixed truncation -/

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
theorem req_one (B : ℝ) (L : Finset (Probe ι)) : 1 ∈ required B L :=
  mem_insert_self ..

theorem req_tilt (B : ℝ) (L : Finset (Probe ι)) : tiltTest B ∈ required B L :=
  mem_insert_of_mem (mem_insert_self ..)

theorem req_probe (B : ℝ) {c : Probe ι} (hc : c ∈ L) : c.read ∈ required B L :=
  mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hc))

variable [Fintype ι]

theorem accurate.count (H : accurate P ν t L y B ρ n)
    (ht : Mesh B δ t) (hy : 1 < y) (hn : n ∈ support (pool P t y))
    (hη : 2*ρ ≤ η) : (omega n:ℝ) ≤ (mass ν + η)*S y^2 := by
  have hh := H 1 (req_one B L)
  rw [ht.test_one hy hn,readings_unit] at hh
  rw [← div_le_iff₀ (sq_pos_of_pos (S_pos hy))]
  linarith [(abs_le.mp hh).2]

theorem accurate.upper (H : accurate P ν t L y B ρ n)
    (ht : Mesh B δ t) (hy : 1 < y) (hn : n ∈ support (pool P t y))
    (hb : 0 < B) (hθ : first ν + 2*ρ*B ≤ θ) : (n:ℝ) ≤ exp (θ*y) := by
  have hh := (abs_le.mp (H (tiltTest B) (req_tilt B L))).2
  rw [ht.test_log hy hn,readings_tilt,S_sq hy] at hh
  have hp := zero_lt_one.trans hy
  have hl := log_pos hy
  rw [show log (n:ℝ) / log y / B / (y/log y) = log (n:ℝ)/y/B by field_simp,
    ← sub_div,div_le_iff₀ hb] at hh
  have hw := ht.window P ν 1 hy
  have hn' := hw.pos hn
  rw [← log_le_iff_le_exp (by positivity),← div_le_iff₀ hp]
  linarith

theorem accurate.weak (H : accurate P ν t L y B ρ n)
    (ht : Mesh B δ t) (hy : 1 < y) (hn : n ∈ support (pool P t y)) :
    ∀ c ∈ L, |c.eval (emp P y n) - c.eval ν| ≤ 2*ρ := by
  intro c hc
  have hh := H c.read (req_probe B hc)
  rw [ht.test_probe hy hn,c.readings_eq] at hh
  exact hh

variable {σ K : ℝ} {U : Set (Profile ι)}

def Pointwise (P : Classes ι) (ν : Profile ι) (t : Finset Cell) (G : ι × Cell → ℝ → ℝ)
    (U : Set (Profile ι)) (y B θ σ η r K : ℝ) :=
  ∃ (a : Finset ℕ) (D : ℝ), a ⊆ support (pool P t y) ∧
    Chosen P y B θ σ η (mass ν + η) r (saving B σ) K D a
      (coeff (pool P t y) (recipe P t G y)) ∧ ∀ n ∈ a, emp P y n ∈ U

end
end
end ConductorCutoffs.Cells
