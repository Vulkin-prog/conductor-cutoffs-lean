module

public import ConductorCutoffs.TileTests

/-! # Bounding integer size and the number of prime factors -/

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

def Controlled (P : Classes ι) (ν : Profile ι) (t : Finset Cell) (L : Finset (Probe ι))
    (y B α ρ : ℝ) (n : ℕ) :=
  ∀ f ∈ basic B L, |test (label P t y f) n / S y^2 - target ν t α f| ≤ 2*ρ

theorem Controlled.count (H : Controlled P ν t L y B α ρ n)
    (ht : Mesh B δ t) (ha : α ≤ 1) (hy : 1 < y)
    (hn : n ∈ support (pool P t y)) :
    (omega n:ℝ) ≤ (mass ν + 2*ρ)*S y^2 := by
  have hw := ht.window P ν α hy
  have he : test (label P t y 1) n = omega n := by
    refine (sum_congr rfl (g := fun _ ↦ (1:ℝ)) ?_).trans (by simp [omega])
    intro p hp
    obtain ⟨k,hk,h'⟩ := mem_biUnion.mp (hw.sub hn hp)
    rw [ht.label_eq hy hk h']
    rfl
  have hu := (abs_le.mp (H 1 (mem_insert_self ..))).2
  rw [he] at hu
  rw [← div_le_iff₀ (sq_pos_of_pos (S_pos hy))]
  linarith [ht.count_target ν ha]

theorem Mesh.edge_target (ht : Mesh B δ t) (hb : 0 < B) (hd : 0 ≤ δ)
    (hi : InBudget ν) (ha : 0 ≤ α) : target ν t α (edge B)*B ≤ α*(1+δ) := by
  rw [target,mul_assoc,Finset.sum_mul,tiles,sum_product]
  refine mul_le_mul_of_nonneg_left ?_ ha
  have h₀ : Profiles.first ν + δ*Profiles.mass ν ≤ 1+δ :=
    add_le_add hi.2 (mul_le_of_le_one_right hd (Transition.mass_upper hi))
  refine le_trans ?_ h₀
  rw [Profiles.first,Profiles.mass,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ ↦ le_trans ?_ (ht.first hd (hi.1 j))
  exact le_of_eq (sum_congr rfl fun i _ ↦ by
    rw [mul_assoc,edge,div_mul_cancel₀ _ hb.ne']; rfl)

theorem Controlled.upper (H : Controlled P ν t L y B α ρ n)
    (ht : Mesh B δ t) (hb : 0 < B) (hd : 0 ≤ δ)
    (hi : InBudget ν) (ha : 0 ≤ α) (hy : 1 < y)
    (hn : n ∈ support (pool P t y)) (hθ : α*(1+δ)+2*ρ*B ≤ θ) :
    (n:ℝ) ≤ exp (θ*y) := by
  have hw := ht.window P ν α hy
  have hv := hw.pos hn
  have hlog := log_pos hy
  have h₀ : log (n:ℝ) / log y ≤ test (label P t y (edge B)) n * B := by
    rw [← Euler.log_factorization hv,Finset.sum_div,test,Finset.sum_mul]
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨k,hk,h'⟩ := mem_biUnion.mp (hw.sub hn hp)
    rw [Nat.factorization_eq_one_of_squarefree (hw.sq hn) (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp),Nat.cast_one,one_mul,ht.label_eq hy hk h',edge,
      div_mul_cancel₀ _ hb.ne']
    exact (point_mem hy h').2
  have hs := sq_pos_of_pos (S_pos hy)
  have h₁ := (abs_le.mp (H (edge B) (mem_insert_of_mem (mem_insert_self ..)))).2
  have h₂ : test (label P t y (edge B)) n * B / S y^2 ≤ θ := by
    rw [mul_div_right_comm]
    exact le_trans (mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mp h₁) hb.le)
      (by rw [add_mul]; linarith [ht.edge_target hb hd hi ha])
  have hh := h₀.trans ((div_le_iff₀ hs).mp h₂)
  rw [S_sq hy,← mul_div_assoc,div_le_div_iff_of_pos_right hlog] at hh
  exact (log_le_iff_le_exp (by positivity)).mp hh

end
end
end ConductorCutoffs.Cells
