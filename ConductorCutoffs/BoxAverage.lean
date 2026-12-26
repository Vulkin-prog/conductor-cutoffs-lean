module

public import ConductorCutoffs.CycleIntervals
public import ConductorCutoffs.PrimitiveOrthogonal
public import ConductorCutoffs.PrimeExtension

/-! # Averages over real dyadic intervals -/

namespace ConductorCutoffs.Signs
open Real Finset Filter ArithmeticFunction PrimeVariance
open scoped Topology
open scoped Classical ComplexConjugate

@[expose] public section
noncomputable section

variable {d e f g h j k l m n p q r x z : ℕ} {a : ℤ} {X Y M N V Q D : ℝ}
open FreeNumerator Resonator Primes
variable {F G : ℕ → ℝ} {y B θ σ η K c A r' : ℝ} {s : Finset ℕ} {γ : ℕ → ℝ}
variable {ι : Type*} {P : Classes ι}

def av (X : ℝ) (F : ℕ → ℝ) := (∑ n ∈ box X, F n)/X

theorem av_const (hx : 0 < X) (c : ℝ) (hc : 0 ≤ c) : av X (fun _ ↦ c) ≤ 2*c := by
  rw [av,sum_const,nsmul_eq_mul,div_le_iff₀ hx,mul_right_comm (2:ℝ) c X]
  exact mul_le_mul_of_nonneg_right (card_box hx.le) hc

theorem av_mono (hx : 0 ≤ X) (h : ∀ n ∈ box X, F n ≤ G n) : av X F ≤ av X G :=
  div_le_div_of_nonneg_right (sum_le_sum h) hx

theorem av_nn (hx : 0 ≤ X) (h : ∀ n ∈ box X, 0 ≤ F n) : 0 ≤ av X F :=
  div_nonneg (sum_nonneg h) hx

theorem av_sum {α : Type*} (X : ℝ) (t : Finset α) (F : α → ℕ → ℝ) :
    av X (fun n ↦ ∑ i ∈ t, F i n) = ∑ i ∈ t, av X (F i) := by
  simp only [av,← Finset.sum_div]
  rw [sum_comm]

theorem av_add (X : ℝ) (F G : ℕ → ℝ) :
    av X (fun n ↦ F n + G n) = av X F + av X G := by
  rw [av,av,av,sum_add_distrib,add_div]

theorem av_mul (X c : ℝ) (F : ℕ → ℝ) : av X (fun n ↦ c * F n) = c * av X F := by
  rw [av,av,← Finset.mul_sum,mul_div_assoc]

theorem av_swap (X Y : ℝ) (F : ℕ → ℕ → ℝ) :
    av X (fun m ↦ av Y (F m)) = av Y (fun n ↦ av X (fun m ↦ F m n)) := by
  simp only [av,← Finset.sum_div]
  rw [sum_comm,div_div,div_div,mul_comm X]

theorem av_abs (hx : 0 ≤ X) (F : ℕ → ℝ) : |av X F| ≤ av X (fun n ↦ |F n|) := by
  rw [av,av,abs_div,abs_of_nonneg hx]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) hx

theorem Cycle.av_le (hf : Cycle d F) (hd : 0 < d) (hx : 0 < X) :
    av X F ≤ avg d F + 2*d/X * avg d (fun m ↦ |F m|) := by
  rw [av,div_le_iff₀ hx,add_mul,mul_right_comm (2*d/X) _ X,div_mul_cancel₀ _ hx.ne']
  linarith [(abs_le.mp (hf.interval hd hx.le)).2]

theorem Cycle.av_abs (hf : Cycle d F) (hd : 0 < d) (hx : 0 < X) (hu : (d:ℝ) ≤ X) :
    av X (fun m ↦ |F m|) ≤ 3 * avg d (fun m ↦ |F m|) := by
  have hh := hf.abs.av_le hd hx
  simp only [abs_abs] at hh
  have hl : 2*d/X ≤ 2 := (div_le_iff₀ hx).mpr (by linarith)
  have hn := avg_nonneg d (fun m ↦ abs_nonneg (F m))
  exact hh.trans (by linarith [mul_le_mul_of_nonneg_right hl hn])

end
end
end ConductorCutoffs.Signs
