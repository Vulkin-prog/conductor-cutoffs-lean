module

public import ConductorCutoffs.Law

/-! # The product sign law, including arbitrary prescribed means -/

namespace ConductorCutoffs.Cube
open Real Finset Filter
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {s t x z : Finset ℕ} {u v : ℕ → ℝ} {i j r : ℕ}
variable {α β : Type*}

abbrev Sample := Finset ℕ

def bit (x : Sample) (i : ℕ) : ℝ := if i ∈ x then 1 else -1

def prob (u : ℕ → ℝ) (i : ℕ) := (1+u i)/2

def weight (s : Finset ℕ) (u : ℕ → ℝ) (x : Sample) :=
  (∏ i ∈ x, prob u i) * ∏ i ∈ s \ x, (1-prob u i)

def Legal (s : Finset ℕ) (u : ℕ → ℝ) := ∀ i ∈ s, |u i| ≤ 1

def E [AddCommMonoid α] [Module ℝ α] (s : Finset ℕ) (u : ℕ → ℝ)
    (F : Sample → α) := ∑ x ∈ s.powerset, weight s u x • F x

abbrev fair [AddCommMonoid α] [Module ℝ α] (s : Finset ℕ) (F : Sample → α) := E s 0 F

theorem bit_abs (x : Sample) (i : ℕ) : |bit x i| = 1 := by unfold bit;split <;> simp

theorem bit_sq (x : Sample) (i : ℕ) : bit x i ^ 2 = 1 := by unfold bit;split <;> simp

theorem bit_cases (x : Sample) (i : ℕ) : bit x i = 1 ∨ bit x i = -1 := by
  unfold bit
  split <;> simp

theorem legal_zero (s : Finset ℕ) : Legal s 0 := fun _ _ ↦ by simp

theorem Legal.sub (h : Legal s u) (ht : t ⊆ s) : Legal t u := fun i hi ↦ h i (ht hi)

theorem Legal.range (h : Legal s u) (hi : i ∈ s) : prob u i ∈ Set.Icc (0:ℝ) 1 := by
  have hh := abs_le.mp (h i hi)
  unfold prob
  constructor <;> linarith

theorem Legal.nonneg (h : Legal s u) (hx : x ∈ s.powerset) : 0 ≤ weight s u x :=
  mul_nonneg (prod_nonneg fun _ hi ↦ (h.range (mem_powerset.mp hx hi)).1)
    (prod_nonneg fun _ hi ↦ sub_nonneg.mpr (h.range (mem_sdiff.mp hi).1).2)

theorem normalized (s : Finset ℕ) (u : ℕ → ℝ) : ∑ x ∈ s.powerset, weight s u x = 1 := by
  unfold weight
  rw [← prod_add]
  simp

theorem weight_off (hi : i ∉ s) (hx : x ⊆ s) (u : ℕ → ℝ) :
    weight (insert i s) u x = (1-prob u i)*weight s u x := by
  have hh : insert i s \ x = insert i (s \ x) := by
    ext j
    have hu : i ∉ x := fun h ↦ hi (hx h)
    by_cases h : j = i <;> simp [h,hu]
  rw [weight,weight,hh,prod_insert (by simp [hi])]
  ring

theorem weight_on (hi : i ∉ s) (hx : x ⊆ s) (u : ℕ → ℝ) :
    weight (insert i s) u (insert i x) = prob u i * weight s u x := by
  have hh : insert i s \ insert i x = s \ x := by
    ext j
    by_cases h : j = i <;> simp [h,hi]
  rw [weight,weight,hh,prod_insert (fun h ↦ hi (hx h)),mul_assoc]

theorem split_sum [AddCommMonoid α] (hi : i ∉ s) (F : Sample → α) :
    ∑ x ∈ (insert i s).powerset, F x = ∑ x ∈ s.powerset, (F x + F (insert i x)) := by
  have hh : Disjoint s.powerset (s.powerset.image (insert i)) := by
    refine disjoint_left.mpr fun x hx hx' ↦ ?_
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx'
    exact hi (mem_powerset.mp hx (mem_insert_self ..))
  have hinj : Set.InjOn (insert i) (s.powerset : Set (Finset ℕ)) := by
    intro x hx z hz h
    have hx' : i ∉ x := fun hh ↦ hi (mem_powerset.mp hx hh)
    have hz' : i ∉ z := fun hh ↦ hi (mem_powerset.mp hz hh)
    simpa [hx',hz'] using congrArg (fun u ↦ erase u i) h
  rw [powerset_insert,sum_union hh,sum_image hinj,sum_add_distrib]

end
end
end ConductorCutoffs.Cube
