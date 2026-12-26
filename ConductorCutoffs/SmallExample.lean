module

public import ConductorCutoffs.SmallCharacter
public import ConductorCutoffs.ManyConductors

/-! # The reciprocal lower cutoff example -/

namespace ConductorCutoffs.Examples
open Finset FreeNumerator PrimeVariance Real
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

open DirichletCharacter FreeNumerator.Conduct
variable {X M N Q F D : ℝ} {r q : ℕ}

theorem extract [NeZero q] (χ : DC q) (g : (ZMod q)ˣ → ℂ) :
    ∃ a : (ZMod q)ˣ, ‖∑ x, g x * χ x.val‖ ≤ (q.totient:ℝ) * ‖g a‖ := by
  obtain ⟨a,_,he⟩ := exists_max_image univ (fun x ↦ ‖g x‖) univ_nonempty
  refine ⟨a,(norm_sum_le _ _).trans ?_⟩
  have hh (x : (ZMod q)ˣ) : ‖g x * χ x.val‖ = ‖g x‖ := by
    rw [norm_mul,χ.unit_norm_eq_one x,mul_one]
  simpa only [hh,sum_const,nsmul_eq_mul,card_univ,ZMod.card_units_eq_totient] using
    sum_le_sum (f := fun x ↦ ‖g x‖) (g := fun _ ↦ ‖g a‖) he

theorem small_row (b : Large X M N Q F D) (h : q ∈ box Q) (hc : mass q ≤ C)
    (hr : r ∣ q) {ψ : DC r} (hψ : ψ ∈ primitive r) (ht : δ ≤ |multiplier q F D r|) :
    ∃ (c : ℕ) (α : ℕ → ℂ), c.Coprime q ∧ l2 (box M) α ≤ √M ∧
      δ^6/64 ≤ (Q/X*‖form M N F D q c α (halfChar ψ)‖)^2 := by
  let : NeZero q := ⟨(pos_box h).ne'⟩
  let χ := changeLevel hr ψ
  let g (a : (ZMod q)ˣ) := form M N F D q a.val.val (halfChar χ) (halfChar ψ)
  obtain ⟨a,he⟩ := extract χ g
  have hχ : χ.conductor = r := (ψ.conductor_changeLevel hr).trans ((mem_primitive _).mp hψ)
  have heq : ∑ x, g x * χ x.val = ((copSet N q).card:ℂ) * ((copSet M q).card:ℂ) *
      (multiplier q F D χ.conductor:ℂ) / 4 := form_coeff hr ψ M N F D
  rw [heq,hχ,norm_div,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat] at he
  have hd := delta_pos
  have hn := b.np
  have hm := b.mp
  have hx := b.xp
  have hh : δ^3 * X /4 ≤ 2*Q * ‖g a‖ := by
    calc
      _ = (δ*N) * (δ*M) * δ /4 := by rw [← b.x]; ring
      _ ≤ ((copSet N q).card:ℝ) * ((copSet M q).card:ℝ) * |multiplier q F D r| /4 := by
        gcongr
        · exact many_units (pos_box h) hc b.nlarge
        · exact many_units (pos_box h) hc b.mlarge
      _ ≤ _ := he.trans (mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (Nat.totient_le q)).trans (le_box b.qp.le h)) (norm_nonneg _))
  have hl : δ^3/8 ≤ Q/X*‖g a‖ := by field_simp; linarith
  refine ⟨a.val.val,halfChar χ,ZMod.val_coe_unit_coprime _,half_ok b.mp.le χ,?_⟩
  exact le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (by positivity) hl 2)

theorem example_small (b : Large X M N Q F D) :
    Attains X M N Q F D (1 / min F D) := by
  obtain ⟨r,hp,ho,hg,hu,hl,hr⟩ := small_choice (enough_size.trans b.lowlarge)
  have hδ := delta_pos
  have hh := many_primitive (U := r) hp ho hg (by linarith)
  obtain ⟨ψ,hψ⟩ := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hh))
  let w (q : ℕ) := if q ∈ mods Q r then δ^6/64 else 0
  have hw (q : ℕ) (h : q ∈ box Q) (ht : 0 < w q) :
      ∃ (c : ℕ) (α : ℕ → ℂ), c.Coprime q ∧ l2 (box M) α ≤ √M ∧
        w q ≤ (Q/X*‖form M N F D q c α (halfChar ψ)‖)^2 := by
    unfold w at *
    split at ht
    · next hs =>
      obtain ⟨_,htwo,hd,hc⟩ := mem_mods hp b.qp hs
      rw [ite_eq_left hs]
      exact small_row b h (hc hg) hd hψ (large_mult (pos_box h) hd htwo ho (hc hg) hr)
    · exact (lt_irrefl _ ht).elim
  obtain ⟨z,hz,_,he⟩ := assemble b.toParameters (half_ok b.np.le ψ) w hw
  refine ⟨z,hz,le_trans ?_ he⟩
  have hs : mods Q r ⊆ box Q := fun _ h ↦ (mem_mods hp b.qp h).1
  unfold w
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul]
  have hq := b.qp
  have hL := b.low
  have hm : Q/(12*min F D) ≤ ((mods Q r).card:ℝ) :=
    (div_le_div_of_nonneg_left hq.le (by positivity) (show (6:ℝ)*r ≤ 12*min F D by linarith)).trans
      (mods_count hp (hu.trans b.highle))
  calc
    _ = Q/(12*min F D) * (δ^6/64) / Q := by unfold factor; field_simp; ring
    _ ≤ _ := by gcongr

end
end
end ConductorCutoffs.Examples
