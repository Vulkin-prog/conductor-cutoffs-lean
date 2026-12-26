module

public import ConductorCutoffs.GramDilation
public import ConductorCutoffs.PrimeExtension

/-! # A common admissible dilation with a prescribed Möbius sign -/

namespace ConductorCutoffs.Gram
open Real Finset Filter ArithmeticFunction Primes Profiles Resonator Cells
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {ι : Type*} {P : Classes ι} {ν : Profile ι} {O : Set (Profile ι)}
variable {m n p q k : ℕ} {a s : Finset ℕ} {x : ℕ → ℝ} {y B θ σ η r K D : ℝ} {A : ℕ → Prop}

theorem sign_switch {z c : ℝ} (h : Chosen P y B θ σ η z r c K D a x) (hA : SignChoice A) (hq : q.Prime) :
    ∃ k : ℕ, (k = 1 ∨ k = q) ∧ ∀ p : ℕ, p.Prime → k.Coprime p →
      ∀ n ∈ a, n.Coprime (k*p) → A (n*(k*p)) := by
  obtain ⟨e,he,h'⟩ := hA
  obtain ⟨m,hm⟩ := h.ne
  obtain ⟨k,hk,hz⟩ := switch he (abs_moebius_eq_one_of_squarefree (h.sf m hm)) hq
  refine ⟨k,hk,fun p hp hc n hn hc' ↦ h' _ ?_ ?_⟩
  · have hs : Squarefree k := hk.elim (fun h ↦ h.symm ▸ squarefree_one)
      (fun h ↦ h.symm ▸ hq.squarefree)
    exact Nat.squarefree_mul_iff.mpr ⟨hc',h.sf n hn,Nat.squarefree_mul_iff.mpr
      ⟨hc,hs,hp.squarefree⟩⟩
  have heq : moebius n = moebius m := by
    rw [parity_mu (h.sf n hn),parity_mu (h.sf m hm),h.slice.parity n hn m hm]
  rw [isMultiplicative_moebius.map_mul_of_coprime hc',
    isMultiplicative_moebius.map_mul_of_coprime hc,heq,moebius_apply_prime hp,hz]

variable [Fintype ι]

theorem embed {z c : ℝ} (h : Chosen P y B θ σ η z r c K D a x)
    (hu : ∀ n ∈ a, Stable P y (2*η) O n)
    (hy : 1 < y) (hb : 1 < B) (he : 0 < η) (ht : 2 / S y^2 ≤ η)
    (hq : q.Prime) (ha : P.admissible q) (hq' : (q:ℝ) ≤ y)
    (hl : k = 1 ∨ k = q) (hp : p.Prime) (hp' : P.admissible p) (hL : y^B < p)
    (h₁ : 3/5*(exp y / D) < ((k*p:ℕ):ℝ)) (h₂ : ((k*p:ℕ):ℝ) ≤ 7/10*(exp y / D))
    (hf : k.Coprime p → ∀ n ∈ a, n.Coprime (k*p) → A (n*(k*p))) :
    a.image (·*(k*p)) ⊆ restricted P y A O := by
  obtain ⟨h₀,hk,hk',hk''⟩ := small_switch hq ha hl
  have hu' := (show (k:ℝ) ≤ q by exact_mod_cast hk).trans hq'
  have hg := hu'.trans_lt ((show y ≤ y^B by simpa using rpow_le_rpow_of_exponent_le hy.le hb.le).trans_lt hL)
  have hc : k.Coprime p := (hp.coprime_iff_not_dvd.mpr fun hh ↦
    hg.not_ge (by exact_mod_cast Nat.le_of_dvd h₀ hh)).symm
  have hsf := Nat.squarefree_mul_iff.mpr ⟨hc,hk',hp.squarefree⟩
  have hkp := Nat.mul_pos h₀ hp.pos
  have had := hk''.mul hp' h₀ hp.pos
  have hm : mass (emp P y (k*p)) ≤ 2*η := by
    have hh : omega k ≤ 1 := by
      rcases hl with rfl|rfl
      · simp [omega]
      rw [omega_prime hq]
    have h' : (omega (k*p):ℝ) ≤ 2 := by
      have hh' := omega_mul_le h₀ hp.pos
      rw [omega_prime hp] at hh'
      exact_mod_cast (show omega (k*p) ≤ 2 by omega)
    exact (small_mass hsf had).trans ((div_le_div_of_nonneg_right h' (sq_nonneg _)).trans
      (by linarith))
  intro d hd
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hd
  obtain ⟨hv,hw⟩ := h.slice.range n hn
  obtain ⟨hh,h'⟩ := dyad h.slice.lower hv hw h₁ h₂
  have hn' := h.positive hn
  have hc' := (small_coprime h₀ hu' (fun l h₃ ↦ (h.factors n hn l h₃).1) hn').mul_right
    (large_coprime hp hL (fun l h₃ ↦ (h.factors n hn l h₃).2) hn')
  have ha' := (h.admissible n hn).mul had hn' hkp
  have h₃ := unit_budget P (Nat.mul_pos hn' hkp) ha' hy hh
  exact mem_restricted.mpr ⟨hh,h',ha',hf hc n hn hc',hu n hn _ hkp had
    ⟨h₃.1,h₃.2.trans (by norm_num)⟩ hm⟩

end
end
end ConductorCutoffs.Gram
