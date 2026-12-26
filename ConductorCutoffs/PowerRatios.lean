module

public import ConductorCutoffs.PowerProducts
public import ConductorCutoffs.RatioEnergy

/-! # Multiplicity one in a dyad of arguments or a dyad of values -/

namespace ConductorCutoffs.ShiftedPowers
open Finset FreeNumerator Restricted
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {k x y : ℕ} {S : Finset ℕ} {R : ℝ}

def family (k : ℕ) : Set ℕ := Set.range (val k)

theorem close (hr : 0 ≤ R) (hx : x ∈ box R) (hy : y ∈ box R) : x < 2*y := by
  have he := (le_box hr hx).trans_lt (mul_lt_mul_of_pos_left
    ((mem_box hr).mp hy).1 zero_lt_two)
  exact_mod_cast he

theorem fiber_unique (hp : ∀ a ∈ S, 0 < a)
    (hu : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → a*d = c*b → a = c ∧ b = d) :
    bounded S 1 := by
  refine ⟨le_rfl,?_,?_⟩
  · intro a ha
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
    exact Nat.cast_pos.mpr (hp _ hn)
  intro w _ hw
  rw [Nat.cast_le_one]
  refine card_le_one.mpr ?_
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd
  obtain ⟨⟨ha,hb⟩,he⟩ := mem_ratioFiber.mp hab
  obtain ⟨⟨hc,hd⟩,he'⟩ := mem_ratioFiber.mp hcd
  change a/b = w at he
  change c/d = w at he'
  obtain ⟨a,ha0,ea⟩ := mem_image.mp ha
  obtain ⟨b,hb0,eb⟩ := mem_image.mp hb
  obtain ⟨c,hc0,ec⟩ := mem_image.mp hc
  obtain ⟨d,hd0,ed⟩ := mem_image.mp hd
  dsimp at ea eb ec ed
  subst_vars
  have hb' : (b:ℚ) ≠ 0 := (Nat.cast_pos.mpr (hp _ hb0)).ne'
  have hd' : (d:ℚ) ≠ 0 := (Nat.cast_pos.mpr (hp _ hd0)).ne'
  have hne : a ≠ b := by rintro rfl; exact hw (div_self hb')
  have hh : a*d = c*b := by exact_mod_cast (div_eq_div_iff hb' hd').mp he'.symm
  obtain ⟨rfl,rfl⟩ := hu a ha0 b hb0 c hc0 d hd0 hne hh
  rfl

theorem bounded_arguments (hk : 2 ≤ k) (hr : 0 ≤ R) (hs : S ⊆ box R) :
    bounded (S.image (val k)) 1 := by
  refine fiber_unique ?_ ?_
  · intro a ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact Nat.succ_pos _
  intro a ha b hb c hc d hd hn he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
  have ht (x y : ℕ) (h : x ∈ S) (h' : y ∈ S) : together x y :=
    ⟨close hr (hs h) (hs h'),close hr (hs h') (hs h)⟩
  obtain ⟨h,h'⟩ := (unordered hk (ht x v hx hv) (ht u y hu hy) he).resolve_right (fun h ↦ hn h.1)
  exact ⟨h,h'.symm⟩

theorem bounded_values (hk : 2 ≤ k) (hr : 0 ≤ R) (hs : S ⊆ box R)
    (hf : ∀ n ∈ S, n ∈ family k) : bounded S 1 := by
  refine fiber_unique (fun _ h ↦ pos_box (hs h)) ?_
  intro a ha b hb c hc d hd hn he
  have hp (i : ℕ) (hi : i ∈ S) : 1 < i := by
    have hu := close hr (hs ha) (hs hi)
    have hv := close hr (hs hb) (hs hi)
    have := pos_box (hs ha)
    have := pos_box (hs hb)
    omega
  have hu (x : ℕ) (hx : val k x ∈ S) : 0 < x := by
    by_contra! h
    have ht := hp _ hx
    simp [Nat.eq_zero_of_le_zero h,val,zero_pow (show k ≠ 0 by omega)] at ht
  have ht (x y : ℕ) (h : val k x ∈ S) (h' : val k y ∈ S) : together x y :=
    ⟨input_close hk (hu y h') (close hr (hs h) (hs h')),
     input_close hk (hu x h) (close hr (hs h') (hs h))⟩
  obtain ⟨x,rfl⟩ := hf _ ha
  obtain ⟨y,rfl⟩ := hf _ hb
  obtain ⟨u,rfl⟩ := hf _ hc
  obtain ⟨v,rfl⟩ := hf _ hd
  obtain ⟨h,h'⟩ := (unordered hk (ht x v ha hd) (ht u y hc hb) he).resolve_right (fun h ↦ hn h.1)
  exact ⟨h,h'.symm⟩

end
end
end ConductorCutoffs.ShiftedPowers
