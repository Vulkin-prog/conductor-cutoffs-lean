module

public import ConductorCutoffs.TileProbes

/-! # Selection for a fixed mesh and deterministic tolerances -/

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

variable {σ K : ℝ} {O : Set (Profile ι)}

structure Scheme (P : Classes ι) (ν : Profile ι) (t : Finset Cell) (L : Finset (Probe ι))
    (O : Set (Profile ι)) (r B θ α δ ε ρ η : ℝ) : Prop where
  mesh : Mesh B δ t
  gentle : Gentle t L ε
  weak : ∀ (y : ℝ) (n : ℕ), 0 < n → (∀ c ∈ L, |c.eval (emp P y n) - c.eval ν| ≤ 7*ε) →
    Stable P y (2*η) O n
  budget : InBudget ν
  left : 0 < B
  tail : 1/B ≤ ε
  small : 2*ε ≤ 1
  width : 0 ≤ δ
  shrink : α ∈ Set.Icc (0:ℝ) 1
  scale : 1-α ≤ ε
  reach : r < √α * truncated ν P.b B
  level : α*(1+δ)+2*ρ*B ≤ θ
  spare : θ ≤ 1
  slack : 0 < ρ
  tight : ρ ≤ ε
  few : 2*ρ ≤ η

/-- All the inequalities use the same coefficients on the same set. -/
def Selected (P : Classes ι) (ν : Profile ι) (O : Set (Profile ι))
    (y B θ σ η r K : ℝ) :=
  ∃ (a : Finset ℕ) (D : ℝ) (x : ℕ → ℝ),
    Chosen P y B θ σ η (mass ν + η) r (saving B σ) K D a x ∧
    ∀ n ∈ a, Stable P y (2*η) O n

theorem Scheme.select (h : Scheme P ν t L O r B θ α δ ε ρ η) (hs : 0 < σ) :
    ∃ K, 0 < K ∧ ∀ᶠ y : ℝ in atTop, Selected P ν O y B θ σ η r K := by
  obtain ⟨K,R,hk,hr,hd⟩ := h.mesh.data P h.budget h.shrink.1 h.shrink.2 h.reach
  have he := h.slack.le.trans h.tight
  have hη : 0 < η := lt_of_lt_of_le (mul_pos two_pos h.slack) h.few
  have hc := Resonator.select P (height P ν t α) (signed B L).card h.left hk hr
    h.spare hs hη h.slack
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 1,hd,hc,h.mesh.control P ν L h.shrink.1 h.slack]
    with y hy H hs' ht
  have hu (n : ℕ) (hn : n ∈ survivors P ν t L y B α ρ) :
      (n:ℝ) ≤ exp (θ*y) ∧ (omega n:ℝ) ≤ (mass ν + η)*S y^2 := by
    have Hn : Controlled P ν t L y B α ρ n := ht n hn
    have hn' := (mem_filter.mp hn).1
    exact ⟨Hn.upper h.mesh h.left h.width h.budget h.shrink.1 hy hn' h.level,
      (Hn.count h.mesh h.shrink.2 hy hn').trans
        (mul_le_mul_of_nonneg_right (by linarith [h.few]) (sq_nonneg _))⟩
  obtain ⟨a,D,ha,hh⟩ := hs' H card_image_le (h.mesh.tests_bound h.left hy P L) hu
  refine ⟨a,D,_,hh,fun n hn ↦ h.weak y n (hh.positive hn) ?_⟩
  have Hn : Controlled P ν t L y B α ρ n := ht n (ha hn)
  exact Hn.approx h.mesh h.gentle he h.small h.tight h.left h.tail h.budget
    h.shrink.1 h.shrink.2 h.scale hy (mem_filter.mp (ha hn)).1

end
end
end ConductorCutoffs.Cells
