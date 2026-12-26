module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Data.Finset.NatDivisors
public import Mathlib.Data.ZMod.Units
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Conductor cutoffs, additive frequencies and GCD matrices

Brice Pouly, Zenodo 10.5281/zenodo.25615320, first edition.
The principal assertions concern the difference of two truncated
expansions, the distribution of its large values and spectral bounds
on sets with few representations of nontrivial ratios. Every matrix
norm below is the complex Euclidean operator norm. All logarithms are natural.
-/

open Finset Filter Real
open scoped Classical ComplexConjugate Topology Matrix.Norms.L2Operator
@[expose] public section
noncomputable section

/-! ## Intervals, characters and the two cutoffs -/
namespace PrimeVariance
/-- Complex Dirichlet characters, extended by zero off the units. -/
abbrev DC (q : ℕ) := DirichletCharacter ℂ q
end PrimeVariance
open PrimeVariance
namespace FreeNumerator
variable {ι : Type*} {q : ℕ}
/-- The character exp(2πix) on the real line. -/
def phase (x : ℝ) : ℂ := Complex.exp (x * (2 * Real.pi * Complex.I))
/-- Natural numbers in (X, 2X]. -/
def box (X : ℝ) : Finset ℕ := Ioc ⌊X⌋₊ ⌊2 * X⌋₊
/-- Positive integers at most X. -/
def upto (X : ℝ) := Ioc 0 ⌊X⌋₊
/-- Unnormalised Euclidean norm on a finite set. -/
def l2 (S : Finset ι) (f : ι → ℂ) := √(∑ i ∈ S, ‖f i‖^2)
/-- Consecutive subinterval, possibly empty, of the indicated dyad. -/
structure Segment (N : ℝ) (I : Finset ℕ) : Prop where
  sub : I ⊆ box N
  between : ∀ i ∈ I, ∀ j ∈ I, ∀ k, i ≤ k → k ≤ j → k ∈ I
/-- Monotone in either direction on positive integers. -/
def Steady (h : ℕ → ℝ) :=
  MonotoneOn h (Set.Ioi 0) ∨ AntitoneOn h (Set.Ioi 0)
/-- The points of J at or below the cutoff. -/
def front (J : Finset ℕ) (u : ℝ) := J.filter fun m : ℕ => (m:ℝ) ≤ u
/-- Weighted region sum with second coefficient β and optional moving first endpoint. -/
def domain (β : ℕ → ℂ) (I J : Finset ℕ) (h : ℕ → ℝ) (g : ℕ → ℕ → ℂ) :=
  ∑ n ∈ I, β n * ∑ m ∈ front J (h n), g m n
/-- The standard positive additive character modulo q. The zero-modulus convention is unused. -/
def ch (q : ℕ) (u : ZMod q) : ℂ := if h : q = 0 then 1 else @ZMod.stdAddChar q ⟨h⟩ u
/-- The positive Fourier phase of frequency k/q at m. -/
def ray (q k m : ℕ) := phase (m*((k:ℝ)/q))
/-- The additive character at a/n modulo q on units and zero elsewhere. -/
def recPhase (q : ℕ) (a : ZMod q) (n : ℕ) :=
  if n.Coprime q then ch q (a*(n:ZMod q)⁻¹) else 0
/-- Reduced denominator of a/q for positive q. -/
def denom (q a : ℕ) := q / q.gcd a
/-- Frequencies above the denominator cutoff. -/
def highSet (D : ℝ) (q : ℕ) := (range q).filter fun k => D < (denom q k:ℝ)
/-- Additive kernel summing high frequencies, with nonunit m retained. -/
def upper (D : ℝ) (q c m n : ℕ) :=
  (q:ℂ)⁻¹ * ∑ k ∈ highSet D q, conj (ray q k m)*recPhase q ((c:ZMod q)*k) n
/-- Representatives of the invertible residue classes. -/
def units (d : ℕ) := (range d).filter fun v => v.Coprime d
/-- Indices for the dyadic cover. -/
def levels (Y : ℝ) := range (⌊2*log Y⌋₊+2)
/-- Dyadic left endpoints, starting at one half. -/
def dyads (Y : ℝ) := (levels Y).image fun j => (2:ℝ)^j/2
namespace Conduct
/-- First weights indexed by q, shared second weights and a residue at each q. -/
structure Data where
  α : ℕ → ℕ → ℂ
  β : ℕ → ℂ
  c : ℕ → ℕ
/-- Reduced residues and the two norm constraints of §1. -/
structure Data.Ok (z : Data) (M N Q : ℝ) : Prop where
  cop : ∀ q ∈ box Q, (z.c q).Coprime q
  first : l2 (box N) z.β ≤ √N
  second : ∀ q ∈ box Q, l2 (box M) (z.α q) ≤ √M
/-- Intervals I for n, J for m and an upper endpoint for m depending on n. -/
structure Region where
  I : ℕ → Finset ℕ
  J : ℕ → Finset ℕ
  h : ℕ → ℕ → ℝ
/-- Both intervals and a monotone endpoint may vary with q. -/
structure Region.Ok (u : Region) (M N Q : ℝ) : Prop where
  first : ∀ q ∈ box Q, Segment N (u.I q)
  second : ∀ q ∈ box Q, Segment M (u.J q)
  steady : ∀ q ∈ box Q, Steady (u.h q)
/-- Character detecting residue c at n. -/
def zeta (c n : ℕ) (χ : DC q) := conj (χ c) * χ n
/-- Congruence indicator minus characters of conductor at most F. -/
def chiDelta (F : ℝ) (q c t : ℕ) : ℂ :=
  (if (t:ZMod q) = c then 1 else 0) -
    (q.totient:ℂ)⁻¹ * ∑ χ : DC q with (χ.conductor:ℝ) ≤ F, zeta c t χ
/-- Bilinear discrepancy after subtracting the low conductors. -/
def Csum (z : Data) (u : Region) (F : ℝ) (q : ℕ) :=
  domain z.β (u.I q) (u.J q) (u.h q)
    (fun m n => z.α q m * chiDelta F q (z.c q) (m*n))
/-- Bilinear sum of the high additive frequencies. -/
def Hsum (z : Data) (u : Region) (D : ℝ) (q : ℕ) :=
  domain z.β (u.I q) (u.J q) (u.h q)
    (fun m n => z.α q m * upper D q (z.c q) m n)
/-- Fixed multiple of log(2X) used in explicit estimates. -/
def logarithm (X : ℝ) := 2^21 * Real.log (2*X)
/-- Fourier coefficient on the units with positive phase. -/
def coef (χ : DC q) (k : ℕ) :=
  (∑ x ∈ units q, χ x * ray q k x)/(q.totient:ℂ)
end Conduct
end FreeNumerator

namespace ConductorCutoffs
/-- Lengths, product X, modulus scale and cutoff range. -/
structure Parameters (X M N Q F D : ℝ) : Prop where
  x : M*N = X
  m : 1 ≤ M
  n : 1 ≤ N
  q : 1 ≤ Q
  qx : Q ≤ X
  f : 1 ≤ F
  d : 1 ≤ D
namespace Profiles
open MeasureTheory
/-- The closed real half-line beginning at 1. -/
abbrev Ray := Set.Ici (1:ℝ)
/-- Lebesgue measure on the ray. -/
def length : Measure Ray := (volume : Measure ℝ).comap Subtype.val
/-- The real coordinate of a point on the ray. -/
def u (x : Ray) := x.val
/-- One finite positive measure per class, with the product weak topology. -/
abbrev Profile (ι : Type*) := ι → FiniteMeasure Ray
/-- Continuous compactly supported perturbation with positive resulting denominator. -/
structure Weight (z : ℝ) where
  w : Ray → ℝ
  cont : Continuous w
  compact : HasCompactSupport w
  pos : ∀ x, 0 < z * u x + w x
universe u_2
/-- Positive slope and a perturbation for each class. -/
structure Trial (ι : Type u_2) where
  z : ℝ
  pos : 0 < z
  tests : ι → Weight z
end Profiles
namespace Profiles
variable {α ι : Type*}
/-- Open-set lower and closed-set upper inequalities with extended real exponents. -/
structure Bounds (l : Filter α) (R : Profile ι → EReal)
    (F : α → Set (Profile ι) → EReal) : Prop where
  lower : ∀ O, IsOpen O → (⨆ ν ∈ O, R ν) ≤ liminf (fun i ↦ F i O) l
  upper : ∀ K, IsClosed K → limsup (fun i ↦ F i K) l ≤ ⨆ ν ∈ K, R ν
end Profiles
namespace Primes
/-- Members of a set of natural numbers up to the real endpoint. -/
def initial (P : Set ℕ) (x : ℝ) := (Icc 0 ⌊x⌋₊).filter (· ∈ P)
/-- Counting function for a set of primes. -/
def count (P : Set ℕ) (x : ℝ) := ((initial P x).card : ℝ)
/-- Counting function divided by x/log x. -/
def ratio (P : Set ℕ) (x : ℝ) := count P x * log x / x
/-- The counting hypothesis of §2. -/
def Density (P : Set ℕ) (b : ℝ) := Tendsto (ratio P) atTop (𝓝 b)
/-- Pairwise disjoint prime sets with strictly positive prescribed densities. -/
structure Classes (ι : Type*) where
  primes : ι → Set ℕ
  b : ι → ℝ
  pos : ∀ j, 0 < b j
  prime : ∀ j p, p ∈ primes j → p.Prime
  disjoint : Pairwise (fun i j ↦ Disjoint (primes i) (primes j))
  density : ∀ j, Density (primes j) (b j)
end Primes
/-- Ordered pairs of elements with a specified ratio. -/
def ratioFiber (A : Finset ℚ) (z : ℚ) :=
  (A ×ˢ A).filter (fun p ↦ p.1 / p.2 = z)
/-- Positive elements and multiplicity at most D for every nontrivial positive ratio. -/
structure RatioBound (A : Finset ℚ) (D : ℝ) : Prop where
  one : 1 ≤ D
  pos : ∀ a ∈ A, 0 < a
  fiber : ∀ z : ℚ, 0 < z → z ≠ 1 → ((ratioFiber A z).card : ℝ) ≤ D
open Polynomial
/-- Existence of two distinct complex roots. -/
def TwoRoots (p : ℂ[X]) : Prop :=
  ∃ x y : ℂ, x ≠ y ∧ p.IsRoot x ∧ p.IsRoot y
/-- Integer polynomial of degree at least two with positive leading coefficient and two distinct roots. -/
structure AdmissiblePoly (P : ℤ[X]) : Prop where
  degree : 2 ≤ P.natDegree
  lead : 0 < P.leadingCoeff
  roots : TwoRoots (P.map (Int.castRingHom ℂ))
end ConductorCutoffs

namespace Cutoffs
open ConductorCutoffs (Parameters RatioBound AdmissiblePoly)
open ConductorCutoffs.Profiles (Ray length u Profile Weight Trial Bounds)
open ConductorCutoffs.Primes (Classes Density)
open PrimeVariance FreeNumerator FreeNumerator.Conduct

-- Give the two shared instance proofs stable names in both modules.
local instance two : Nat.AtLeastTwo 2 := ⟨le_rfl⟩
local instance complexDomain : IsDomain ℂ := inferInstance

/-- Dyads meeting the range between D and Y. -/
def dyadCover (D Y : ℝ) := (dyads Y).filter fun W => D ≤ 2*W ∧ W < Y

section
variable {ι : Type*} {X Q M N F D p η : ℝ} {z : Data} {u : Region}
/-! ## The three comparison inequalities -/
/-- The difference C(F) − H(D) on the same region. -/
def discrepancy (z : Data) (u : Region) (F D : ℝ) (q : ℕ) :=
  Csum z u F q - Hsum z u D q
/-- Absolute value at q multiplied by Q/X. -/
def sizeAt (Q X : ℝ) (u : ℕ → ℂ) (q : ℕ) := Q / X * ‖u q‖
/-- Order-p mean with denominator Q unchanged after restriction. -/
def moment (S : Finset ℕ) (Q X p : ℝ) (u : ℕ → ℂ) :=
  ((∑ q ∈ S, (sizeAt Q X u q)^p) / Q) ^ (1 / p)
/-- The full dyadic error mean. -/
def errorMean (X Q F D p : ℝ) (z : Data) (u : Region) :=
  moment (box Q) Q X p (discrepancy z u F D)
/-- Squared second moments attained by all general data. -/
def values (X M N Q F D : ℝ) : Set ℝ :=
  {v | ∃ (z : Data) (u : Region), z.Ok M N Q ∧ u.Ok M N Q ∧ v = errorMean X Q F D 2 z u ^ 2}
/-- Comparison scale with L = min(F,D) and U = max(F,D). -/
def target (X N F D : ℝ) := 1 / min F D + max F D / N + (max F D)^2 / X
/-- Number of positive divisors, as a real number. -/
def divisorCount (A : ℕ) : ℝ := A.divisors.card
/-- Log exponent for the unweighted character sieve. -/
def Proj.ordinary (a : ℕ) := 3 + 2^(a+1) + 2^(a+1)
/-- Fixed cost of the weighted quadratic estimate. -/
def lightLoss : ℕ := 2+(2+(2+(3+Proj.ordinary 1)))
/-- Log exponent from a divisor moment at order r/(1−r). -/
def divisorLoss (r : ℝ) : ℕ := 1 + 2^⌈r/(1-r)⌉₊
/-- Explicit exponent of the logarithmic loss at p below two. -/
def firstLoss (p : ℝ) := lightLoss + divisorLoss (p/2)
/-- Theorem 1.1, first bound. Arbitrary lengths and every order in [1,2). -/
theorem comparison_first (hp : 1 ≤ p) (hp' : p < 2)
    (b : Parameters X M N Q F D) (hz : Data.Ok z M N Q) (hu : Region.Ok u M N Q) :
    errorMean X Q F D p z u ^ 2 ≤
      (logarithm X)^firstLoss p * (2 * target X N F D + 1/M) := by sorry
/-- Theorem 1.1, second bound. The exponent is uniform for a fixed power gap. -/
theorem comparison_second (hη : 0 < η) :
    ∃ B : ℕ, ∀ {X M N Q F D : ℝ} {z : Data} {u : Region},
      Parameters X M N Q F D → Data.Ok z M N Q → Region.Ok u M N Q →
      N ^ (1/2+η : ℝ) ≤ M →
      errorMean X Q F D 2 z u ^ 2 ≤ (logarithm X)^B * (5 * target X N F D) := by sorry
/-- Theorem 1.1, third bound. Matching lower scale once the smaller cutoff and lengths are large. -/
theorem comparison_lower :
    ∃ Z c : ℝ, 0 < Z ∧ 0 < c ∧ ∀ {X M N Q F D : ℝ}, Parameters X M N Q F D →
      Z ≤ M → Z ≤ N → Z ≤ min F D → max F D ≤ Q →
      c * target X N F D ≤ sSup (values X M N Q F D) := by sorry
end

/-! ## The profile space, entropy, maximizer and deficit -/
namespace Profiles
open MeasureTheory
open scoped ENNReal
/-- First moment. Integrability is required separately. -/
def moment (μ : Measure Ray) := ∫ x, u x ∂μ
/-- Sum of the first moments over the classes. -/
def first {ι : Type*} [Fintype ι] (ν : Profile ι) := ∑ j, moment (ν j)
/-- All first moments are finite and their sum is at most M, by default 1. -/
def InBudget {ι : Type*} [Fintype ι] (ν : Profile ι) (M : ℝ := 1) : Prop :=
  (∀ j, Integrable u (ν j)) ∧ first ν ≤ M
/-- Density of the absolutely continuous part relative to length. -/
def g (μ : Measure Ray) (x : Ray) := (μ.rnDeriv length x).toReal
/-- Entropy contribution of a single class. -/
def term (b : ℝ) (μ : Measure Ray) :=
  2 * ∫ x, √(b * g μ x / u x) ∂length
/-- Integral cost for the positive function zu + w. -/
def price (b z : ℝ) (w : Ray → ℝ) := b * ∫ x, 1/(u x * (z*u x + w x)) ∂length
/-- Positive solution of z(z+t) = B when B is positive. -/
def slope (B t : ℝ) := (√(t^2+4*B)-t)/2
/-- Value z plus the integral cost for a constant perturbation. -/
def peak (B z t : ℝ) := z + price B z (fun _ ↦ t)
/-- Peak for all primes. -/
def phi (t : ℝ) := peak 1 (slope 1 t) t
/-- The linear function zu+t. -/
def tiltMass (z t : ℝ) (x : Ray) := z*u x+t
/-- Density factor b divided by u(zu+t). -/
def kernel (b z t : ℝ) (x : Ray) := b/(u x*tiltMass z t x)
/-- Squared error of the two square roots in the deficit formula. -/
def square (b z t : ℝ) (μ : Measure Ray) (x : Ray) :=
  (√(tiltMass z t x*g μ x) - √(kernel b z t x))^2
/-- Singular contribution plus integral of the squared error. -/
def defect (b z t : ℝ) (μ : Measure Ray) :=
  (∫ x, tiltMass z t x ∂μ.singularPart length) + ∫ x, square b z t μ x ∂length
/-- Optimizer density b divided by u(zu+t)². -/
def starDensity (b z t : ℝ) (x : Ray) := b / (u x * (z*u x+t)^2)
/-- Measure with the proposed optimizer density. -/
def starMeasure (b z t : ℝ) :=
  length.withDensity (fun x ↦ ENNReal.ofReal (starDensity b z t x))
section
variable {b z t : ℝ}
/-- The candidate measure is finite for a nonnegative density parameter and positive denominator. -/
theorem star_finite (hb : 0 ≤ b) (hz : 0 < z) (ht : 0 < z+t) :
    IsFiniteMeasure (starMeasure b z t) := by sorry
end
section
variable {z t : ℝ} {ι : Type*} {c : ι → ℝ}
/-- The candidate optimizer for each class. -/
def star (hc : ∀ j, 0 ≤ c j) (hz : 0 < z) (ht : 0 < z+t) : Profile ι :=
  fun j ↦ ⟨starMeasure (c j) z t,star_finite (hc j) hz ht⟩
end
section
variable {ι : Type*} [Fintype ι] {b : ι → ℝ} {ν : Profile ι} {z t : ℝ}
/-- Total mass over all classes. -/
def mass (ν : Profile ι) := ∑ j, (ν j : Measure Ray).real Set.univ
/-- Sum of the entropy integrals on the budget set. -/
def magnitude (b : ι → ℝ) (ν : Profile ι) := ∑ j, term (b j) (ν j)
/-- Extended entropy with value minus infinity outside the unit budget. -/
def entropy (b : ι → ℝ) (ν : Profile ι) : EReal :=
  if InBudget ν then (magnitude b ν : EReal) else ⊥
/-- Entropy penalised by t times mass on the same budget. -/
def score (b : ι → ℝ) (t : ℝ) (ν : Profile ι) : EReal :=
  if InBudget ν then ((magnitude b ν - t*mass ν : ℝ) : EReal) else ⊥
/-- Total integral cost of a trial. -/
def I (b : ι → ℝ) (W : Trial ι) := ∑ j, price (b j) W.z (W.tests j).w
/-- Sum of the integrals of the perturbations against the profile. -/
def pairing (ν : Profile ι) (W : Trial ι) := ∑ j, ∫ x, (W.tests j).w x ∂(ν j : Measure Ray)
/-- Lemma 2.2. Exact dual formula, including the value outside the budget. -/
theorem dual (hb : ∀ j, 0 ≤ b j) (ν : Profile ι) :
    entropy b ν = ⨅ W : Trial ι, (↑(W.z + I b W + pairing ν W) : EReal) := by sorry
/-- Equation (deficit). The unused budget and the singular mass both enter the deficit. -/
theorem deficit (hb : ∀ j, 0 ≤ b j) (hz : 0 < z) (ht : 0 < z+t) (h : InBudget ν) :
    peak (∑ j, b j) z t - (magnitude b ν - t*mass ν) =
    z*(1-first ν) + ∑ j, defect (b j) z t (ν j) := by sorry
/-- At the optimizing slope, only the stated density attains the peak. -/
theorem unique_maximizer (hb : ∀ j, 0 ≤ b j) (hz : 0 < z) (ht : 0 < z+t)
    (he : z*(z+t) = ∑ j, b j) (ν : Profile ι) :
    score b t ν = (peak (∑ j, b j) z t : EReal) ↔ ν = star hb hz ht := by sorry
/-- Every closed set missing that optimizer has a strict gap in the exponent. -/
theorem strict_gap (hb : ∀ j, 0 ≤ b j) (hz : 0 < z) (ht : 0 < z+t)
    (he : z*(z+t) = ∑ j, b j) {F : Set (Profile ι)}
    (hF : IsClosed F) (ho : star hb hz ht ∉ F) :
    ∃ r : ℝ, r < peak (∑ j, b j) z t ∧ ∀ ν ∈ F, score b t ν < r := by sorry
/-- The logarithmic expression for the integral in the transition function when t is nonzero. -/
theorem price_at_slope (ht : t ≠ 0) :
    price 1 (slope 1 t) (fun _ ↦ t) = -2 * log (slope 1 t)/t := by sorry
end
/-- Maximum over all profiles for a positive total density and arbitrary real tilt. -/
theorem maximum_scaled {ι : Type*} [Fintype ι] {b : ι → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hB : 0 < ∑ j, b j) (t : ℝ) :
    IsGreatest (Set.range (score b t)) (↑(√(∑ j, b j)*phi (t/√(∑ j, b j))) : EReal) := by sorry
/-- The open mass interval of radius η about r. -/
def band (r η : ℝ) := {ν : Profile Unit | |mass ν-r| < η}
/-- Unit density for a single class. -/
def single : Unit → ℝ := fun _ ↦ 1
/-- Supremum of the entropy on the budget set at fixed mass. -/
def envelope (r : ℝ) :=
  sSup {a : ℝ | ∃ ν : Profile Unit, InBudget ν ∧ mass ν = r ∧ magnitude single ν = a}
/-- Deficit from the central quadratic approximation. -/
def gap (r : ℝ) := 2 - 3*(r-1/2)^2 - envelope r
/-- Corollary 8.2. The envelope is invariant under reflection about one half. -/
theorem symmetry {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) : envelope (1-r) = envelope r := by sorry
/-- The expansion through degree four has a sixth order remainder at one half. -/
theorem expansion :
    (fun r ↦ envelope r - (2-3*(r-1/2)^2-81/20*(r-1/2)^4))
      =O[𝓝 (1/2)] (fun r : ℝ ↦ (r-1/2)^6) := by sorry
/-- The exact parametrization of the envelope on the whole open interval. -/
theorem parametrization :
    let f := fun t : ℝ ↦ ∫ x, starDensity 1 (slope 1 t) t x ∂length
    StrictAnti f ∧ Set.range f = Set.Ioo 0 1 ∧
      ∀ t, envelope (f t) = 2 * price 1 (slope 1 t) (fun _ ↦ t) := by sorry
/-- The optimal global quartic constants are 81/20 below and 20 above. -/
theorem best_constants (A B : ℝ) :
    (∀ r ∈ Set.Ioo (0:ℝ) 1, A*(r-1/2)^4 ≤ gap r ∧ gap r ≤ B*(r-1/2)^4) ↔
      A ≤ 81/20 ∧ 20 ≤ B := by sorry
end Profiles

/-! ## Prime classes and the empirical measures -/
namespace Euler
/-- Distinct prime divisors strictly above y. -/
def large (n : ℕ) (y : ℝ) := n.primeFactors.filter (fun p : ℕ ↦ y < p)
end Euler
namespace Primes
open Profiles MeasureTheory Euler ArithmeticFunction
open scoped ENNReal
/-- The prime number theorem for the ordinary primes in this normalization. -/
theorem all_density : Density {p : ℕ | p.Prime} 1 := by sorry
/-- Prime number theorem for every reduced residue class, including 1 and 3 modulo 4. -/
theorem progression_density {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    Density {p : ℕ | p.Prime ∧ p ≡ a [MOD q]} (q.totient : ℝ)⁻¹ := by sorry
/-- All primes as a single class. -/
def all : Classes Unit where
  primes _ := {p | p.Prime}
  b _ := 1
  pos _ := one_pos
  prime _ _ h := h
  disjoint := fun _ _ h ↦ False.elim (h (Subsingleton.elim ..))
  density _ := all_density
/-- Scale of the logarithm of the extremal moment or matrix norm. -/
def S (y : ℝ) := √(y/log y)
/-- Scale of the change in order near two. -/
def H (y : ℝ) := √(y*log y)
/-- A predicate accepting all squarefree numbers of one prescribed Möbius sign. -/
def SignChoice (A : ℕ → Prop) :=
  ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ n : ℕ, Squarefree n → moebius n = e → A n
/-- Logarithmic position of p relative to the lower cutoff y. -/
def point (y : ℝ) (p : ℕ) := log (p:ℝ) / log y
/-- Inclusion on the ray, clipped at one below its endpoint. -/
def ray (x : ℝ) : Ray := ⟨max 1 x,le_max_left ..⟩
/-- Mass equal to vₚ(n)/S² at the logarithmic position of p. -/
def atom (y : ℝ) (n p : ℕ) : Measure Ray :=
  ENNReal.ofReal ((n.factorization p : ℝ)/S y^2) • Measure.dirac (ray (point y p))
instance (y : ℝ) (n p : ℕ) : IsFiniteMeasure (atom y n p) := by constructor; simp [atom]
variable {ι : Type*} (P : Classes ι)
/-- Every prime factor lies in a selected class. -/
def admissible (n : ℕ) := ∀ p ∈ n.primeFactors, ∃ j, p ∈ P.primes j
/-- Prime divisors in class j strictly larger than y. -/
def factors (y : ℝ) (n : ℕ) (j : ι) := (large n y).filter (· ∈ P.primes j)
/-- The profile recording all large prime factors with multiplicities. -/
def emp (y : ℝ) (n : ℕ) : Profile ι := fun j ↦
  ⟨∑ p ∈ factors P y n j, atom y n p, by infer_instance⟩
/-- Logarithm divided by S, with minus infinity at zero. -/
def logRate (y a : ℝ) : EReal :=
  if 0 < a then ((log a / S y : ℝ) : EReal) else ⊥
end Primes
/-! ## The matrix variational principle -/
/-- The normalised GCD entry. -/
def gcdKernel (m n : ℕ) := (m.gcd n : ℝ) / √((m : ℝ)*n)
variable {ι : Type*}
/-- Matrix of the GCD kernel on the given list of indices. -/
def gcdMatrix (V : ι → ℕ) : Matrix ι ι ℂ :=
  Matrix.of (fun a b ↦ (gcdKernel (V a) (V b) : ℂ))
open Primes Profiles
namespace Gram
/-- The matrix on the elements of a finite index set. -/
def matrix (s : Finset ℕ) := gcdMatrix (fun d : s ↦ (d:ℕ))
/-- Euclidean operator norm of the matrix, including zero on the empty set. -/
def spectral (s : Finset ℕ) := ‖matrix s‖
/-- Sum of squares on a finite set. -/
def energy (s : Finset ℕ) (x : ℕ → ℝ) := ∑ d ∈ s, (x d)^2
section
variable (P : Classes ι)
/-- Admissible indices in (V/2,V] satisfying A and the specified profile restriction. -/
def restricted (y : ℝ) (A : ℕ → Prop) (F : Set (Profile ι)) :=
  (upto (exp y)).filter (fun d : ℕ ↦ exp y / 2 < d ∧ (admissible P) d ∧ A d ∧ emp P y d ∈ F)
/-- Scaled logarithm of the restricted matrix norm. -/
def exponent (y : ℝ) (A : ℕ → Prop) (F : Set (Profile ι)) :=
  logRate y (spectral (restricted P y A F))
end
variable [Fintype ι] [Nonempty ι] {α : Type*} {l : Filter α} {Y : α → ℝ} {a' : α → ℕ → Prop}
/-- Theorem 2.1, matrix version. Open and closed bounds even with changing Möbius sign. -/
theorem variational (P : Classes ι) (hy : Tendsto Y l atTop)
    (ha : ∀ᶠ i in l, SignChoice (a' i)) :
    Bounds l (entropy P.b) (fun i ↦ exponent P (Y i) (a' i)) := by sorry
/-- The unrestricted profile set gives twice the square root of the total prime density. -/
theorem global (P : Classes ι) (hy : Tendsto Y l atTop)
    (ha : ∀ᶠ i in l, SignChoice (a' i)) :
    Tendsto (fun i ↦ exponent P (Y i) (a' i) Set.univ) l
      (𝓝 ((2*√(∑ j, P.b j):ℝ) : EReal)) := by sorry
end Gram

/-! ## Fixed residue and common sign classes -/
namespace Examples
/-- Full dyadic rectangle with no further restriction. -/
def full (M N : ℝ) : Region := ⟨fun _ ↦ box N,fun _ ↦ box M,fun _ _ ↦ 2*M⟩
end Examples
open Examples
/-- Theorem 1.1. The lower bound is realized by witnesses on full rectangles. -/
theorem full_lower :
    ∃ Z c : ℝ, 0 < Z ∧ 0 < c ∧ ∀ {X M N Q F D : ℝ}, Parameters X M N Q F D →
      Z ≤ M → Z ≤ N → Z ≤ min F D → max F D ≤ Q →
      ∃ z : Data, z.Ok M N Q ∧ (full M N).Ok M N Q ∧
        c * target X N F D ≤ errorMean X Q F D 2 z (full M N) ^ 2 := by sorry
namespace Cube
/-- Finite set encoding the positive signs. -/
abbrev Sample := Finset ℕ
/-- Sign at an index, negative off the indicated set. -/
def bit (x : Sample) (i : ℕ) : ℝ := if i ∈ x then 1 else -1
end Cube
namespace Signs
open Cube
/-- Prime indices in the first dyad. -/
def firstSet (M : ℝ) := (box M).filter Nat.Prime
/-- A sign at every index of the support and zero elsewhere. -/
def left (s : Finset ℕ) (ω : Sample) (m : ℕ) := if m ∈ s then bit ω m else 0
/-- Additive phase of real frequency ξ. -/
def wave (ξ : ℝ) (n : ℕ) := FreeNumerator.phase (n*ξ)
/-- Fourier sum divided by the dyadic length. -/
def ft (X : ℝ) (β : ℕ → ℝ) (ξ : ℝ) :=
  (∑ n ∈ box X, (β n : ℂ) * wave ξ n) / (X:ℂ)
/-- Uniform bound over all real frequencies. -/
def Quiet (X : ℝ) (α : ℕ → ℝ) (U : ℝ) := ∀ ξ : ℝ, ‖ft X α ξ‖ ≤ U
/-- The fixed integer reduced modulo q when coprime, and 1 on discarded moduli. -/
def representative (a : ℤ) (q : ℕ) :=
  if q.Coprime a.natAbs then (a:ZMod q).val else 1
/-- Two real sequences shared by all moduli and the chosen residue. -/
def datum (a : ℤ) (α β : ℕ → ℝ) : FreeNumerator.Conduct.Data :=
  ⟨fun _ i ↦ α i,fun i ↦ β i,representative a⟩
/-- Natural-valued real length. -/
def IntegralLength (X : ℝ) := ∃ k : ℕ, X = k
/-- The first support contains all primes of the dyad and is contained in the dyad. -/
def Allowed (M : ℝ) (s : Finset ℕ) := firstSet M ⊆ s ∧ s ⊆ box M
/-- Length and modulus range for an enlarged first variable. -/
structure Window (C δ y M Q : ℝ) : Prop where
  integral : IntegralLength (exp y)
  whole : IntegralLength M
  lower : exp y ≤ M
  upper : M ≤ exp y * exp (C*S y)
  low : exp ((1+δ)*y) ≤ Q
  high : Q ≤ M*(exp y)^2
/-- Required Fourier bound exp(−y/√(log y)). -/
def limit (y : ℝ) := exp (-y / √(log y))
/-- Full rectangle, fixed integer, signs on the first support and all second indices, both Fourier bounds. -/
def Common (a : ℤ) (M y : ℝ) (s : Finset ℕ) (z : Data) (u : Region) :=
  ∃ x w : Sample, z = datum a (left s x) (left (box ((exp y)^2)) w) ∧
    u = Examples.full M ((exp y)^2) ∧
    Quiet M (left s x) (limit y) ∧ Quiet ((exp y)^2) (left (box ((exp y)^2)) w) (limit y)
end Signs
namespace Tilted
/-- Normalized size Z at the boundary X = V³. -/
def boundary (V Q : ℝ) (z : Data) (u : Region) (q : ℕ) :=
  √V * sizeAt Q (V^3) (discrepancy z u V V) q
end Tilted

/-! ## The transition in the order of the moment -/
namespace Transition
open Tilted
variable (P : Classes ι)
/-- Admissible moduli in (Q, 2Q]. -/
def full (Q : ℝ) := (box Q).filter (admissible P)
/-- Admissible moduli satisfying the optional condition A and the profile restriction. -/
def selected (y Q : ℝ) (A : ℕ → Prop) (F : Set (Profile ι)) :=
  (full P Q).filter (fun q ↦ A q ∧ emp P y q ∈ F)
/-- The varying order p = 2/(1+t/H). -/
def exponent (t y : ℝ) := 2/(1+t/H y)
/-- Squared p-mean, always using the denominator Q. -/
def moment (T : Finset ℕ) (Q p : ℝ) (Z : ℕ → ℝ) :=
  ((∑ q ∈ T, (Z q)^p)/Q) ^ (2/p)
/-- Attainable squared moments and zero, for data satisfying the extra condition K. -/
def values (y Q p : ℝ) (A : ℕ → Prop) (K : Data → Region → Prop) (F : Set (Profile ι)) :=
  insert 0 {x : ℝ | ∃ (z : Data) (u : Region), z.Ok (exp y) ((exp y)^2) Q ∧ u.Ok (exp y) ((exp y)^2) Q ∧ K z u ∧
    x = moment (selected P y Q A F) Q p (boundary (exp y) Q z u)}
/-- Supremum over those data. -/
def supremum (y Q p : ℝ) (A : ℕ → Prop) (K : Data → Region → Prop) (F : Set (Profile ι)) :=
  sSup (values P y Q p A K F)
/-- Scaled log supremum at the varying order. -/
def rate (y Q t : ℝ) (A : ℕ → Prop) (K : Data → Region → Prop) (F : Set (Profile ι)) :=
  logRate y (supremum P y Q (exponent t y) A K F)
/-- Natural V = exp y, range of Q, and inclusions of a permitted sign and modulus class. -/
structure Boundary (a : ℤ) (δ y Q : ℝ) (A : ℕ → Prop) (K : Data → Region → Prop) : Prop where
  integral : Signs.IntegralLength (exp y)
  low : exp ((1+δ)*y) ≤ Q
  high : Q ≤ (exp y)^3
  moduli : ∃ J : ℕ → Prop, SignChoice J ∧ ∀ q, J q → q.Coprime a.natAbs → A q
  data : ∃ s, Signs.Allowed (exp y) s ∧ ∀ z u, Signs.Common a (exp y) y s z u → K z u
/-- Moduli satisfying J and coprime to the fixed integer. -/
def units (a : ℤ) (Q : ℝ) (J : ℕ → Prop) :=
  (box Q).filter fun q ↦ J q ∧ q.Coprime a.natAbs
end Transition
namespace Transition
variable [Fintype ι] (P : Classes ι) {t δ : ℝ} {a : ℤ} {α : Type*} {l : Filter α}
variable {Y Q' : α → ℝ} {A' : α → ℕ → Prop} {K' : α → Data → Region → Prop}
section
variable [Nonempty ι]
/-- Theorem 2.1, projection version. The rate is entropy minus t times total mass. -/
theorem variational (hy : Tendsto Y l atTop) (ha : a ≠ 0) (hd : 0 < δ)
    (hw : ∀ᶠ i in l, Boundary a δ (Y i) (Q' i) (A' i) (K' i)) (ht : 0 ≤ t) :
    Bounds l (score P.b t) (fun i ↦ rate P (Y i) (Q' i) t (A' i) (K' i)) := by sorry
/-- The full profile space gives the scaled transition function. -/
theorem global (hy : Tendsto Y l atTop) (ha : a ≠ 0) (hd : 0 < δ)
    (hw : ∀ᶠ i in l, Boundary a δ (Y i) (Q' i) (A' i) (K' i)) (ht : 0 ≤ t) :
    Tendsto (fun i ↦ rate P (Y i) (Q' i) t (A' i) (K' i) Set.univ) l
      (𝓝 (↑(√(∑ j, P.b j)*phi (t/√(∑ j, P.b j))) : EReal)) := by sorry
/-- Theorem 1.2, polynomial bounds below two with lower exponent −10 uniform in p. -/
theorem fixed (ha : a ≠ 0) (hd : 0 < δ) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ y : ℝ in atTop, ∀ {Q p : ℝ} {A : ℕ → Prop} {K : Data → Region → Prop},
      Boundary a δ y Q A K → 1 ≤ p → p < 2 →
      k/y^10 ≤ supremum P y Q p A K Set.univ ∧
      supremum P y Q p A K Set.univ ≤ 7*((2:ℝ)^23*y)^firstLoss p := by sorry
end
/-- Theorem 1.2, sharp transition for all primes, including either sign class. -/
theorem near_two (hy : Tendsto Y l atTop) (ha : a ≠ 0) (hd : 0 < δ)
    (hw : ∀ᶠ i in l, Boundary a δ (Y i) (Q' i) (A' i) (K' i)) (ht : 0 ≤ t) :
    Tendsto (fun i ↦ rate Primes.all (Y i) (Q' i) t (A' i) (K' i) Set.univ) l
      (𝓝 (phi t : EReal)) := by sorry
/-- Corollary 8.2, equality of local exponents after narrowing the band of masses. -/
theorem local_mass [l.NeBot] (hy : Tendsto Y l atTop) (ha : a ≠ 0) (hd : 0 < δ)
    (hw : ∀ᶠ i in l, Boundary a δ (Y i) (Q' i) (A' i) (K' i))
    {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun η ↦ liminf (fun i ↦ rate Primes.all (Y i) (Q' i) 0 (A' i) (K' i) (band r η)) l)
      (𝓝[>] 0) (𝓝 (envelope r : EReal)) ∧
    Tendsto (fun η ↦ limsup (fun i ↦ rate Primes.all (Y i) (Q' i) 0 (A' i) (K' i) (band r η)) l)
      (𝓝[>] 0) (𝓝 (envelope r : EReal)) := by sorry
variable {ξ : ℝ}
/-- Upper limit for the extended first length. -/
def longer (y ξ : ℝ) : ℝ := ⌈exp y * exp ((2-ξ)*S y)⌉₊
/-- Second mean over the moduli with the prescribed coprimality condition. -/
def restrictedMean (a : ℤ) (M y Q : ℝ) (J : ℕ → Prop) (z : Data) (u : Region) :=
  Cutoffs.moment (units a Q J) Q (M*(exp y)^2) 2 (discrepancy z u (exp y) (exp y))
/-- Attainable excess above the comparison scale. -/
def Excess (a : ℤ) (M y Q : ℝ) (J : ℕ → Prop) (s : Finset ℕ) (H : ℝ) :=
  ∃ (z : Data) (u : Region), z.Ok M ((exp y)^2) Q ∧ u.Ok M ((exp y)^2) Q ∧
    Signs.Common a M y s z u ∧
    H * Cutoffs.target (M*(exp y)^2) ((exp y)^2) (exp y) (exp y) ≤
      restrictedMean a M y Q J z u ^ 2
variable {d : ℝ}
/-- Corollary 1.3. Exponential lower bound throughout the extended window. -/
theorem extended_excess (ha : a ≠ 0) (hδ : 0 < δ) (hx : ξ ≤ 2) (hd : d < ξ) :
    ∀ᶠ y : ℝ in atTop, ∀ {M Q : ℝ} {J : ℕ → Prop} {s : Finset ℕ},
      Signs.Window 2 δ y M Q → M ≤ longer y ξ → SignChoice J → Signs.Allowed M s →
      Excess a M y Q J s (exp (d*S y)) := by sorry
/-- Corollary 1.3. Any fixed logarithmic loss may fail even at the enlarged length. -/
theorem larger (ha : a ≠ 0) (hx : 0 < ξ) (hx' : ξ ≤ 2) (c : ℝ) (k : ℕ) :
    ∀ᶠ V : ℕ in atTop,
      let y := log (V:ℝ)
      let M : ℝ := ⌈(V:ℝ)*exp ((2-ξ)*S y)⌉₊
      let N := (V:ℝ)^2
      let Q := √(M*N)
      ∀ {J : ℕ → Prop} {s : Finset ℕ}, SignChoice J → Signs.Allowed M s →
      ∃ (z : Data) (u : Region), z.Ok M N Q ∧ u.Ok M N Q ∧ Signs.Common a M y s z u ∧
        c * logarithm (M*N)^k * Cutoffs.target (M*N) N V V <
          Cutoffs.moment (units a Q J) Q (M*N) 2 (discrepancy z u V V)^2 := by sorry
end Transition
/-! ## Prime-factor statistics at zero tilt -/
namespace Concentration
open Gram Tilted
variable {α : Type*} {l : Filter α} {Y Q : α → ℝ} {J : α → ℕ → Prop}
variable {Z : α → Data} {T : α → Region} {P : Classes ι} {M : α → ℕ → ℂ}
/-- Convergence of the scaled logarithm of a quantity to a specified rate. -/
def Sharp (l : Filter α) (Y W : α → ℝ) (r : ℝ) :=
  Tendsto (fun i ↦ logRate (Y i) (W i)) l (𝓝 (r:EReal))
/-- Eventually bounded by exp(−cS) for some c strictly positive. -/
def Small (l : Filter α) (Y F : α → ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, F i ≤ exp (-c*S (Y i))
/-- General data at the boundary, allowing Q from one to the full length. -/
structure Valid (y q : ℝ) (z : Data) (u : Region) : Prop where
  low : 1 ≤ q
  high : q ≤ (exp y)^3
  data : z.Ok (exp y) ((exp y)^2) q
  region : u.Ok (exp y) ((exp y)^2) q
/-- Absolute values of the components of a complex vector. -/
def modulus (x : ℕ → ℂ) (d : ℕ) := ‖x d‖
/-- Normalized eigenvector at the spectral norm. -/
structure Top (s : Finset ℕ) (x : ℕ → ℂ) : Prop where
  unit : energy s (modulus x) = 1
  eigen : ∀ d ∈ s, (spectral s : ℂ)*x d =
    ∑ e ∈ s, (gcdKernel d e:ℂ)*x e
/-- Actual squared moment of the supplied data at the varying order. -/
def observed (P : Classes ι) (y q t : ℝ) (A : ℕ → Prop) (z : Data) (u : Region)
    (K : Set (Profile ι)) :=
  Transition.moment (Transition.selected P y q A K) q (Transition.exponent t y)
    (boundary (exp y) q z u)
/-- Sampling weight proportional to Z to the power p. -/
def modulusWeight (y q t : ℝ) (z : Data) (u : Region) (n : ℕ) :=
  (boundary (exp y) q z u n)^(Transition.exponent t y)
/-- Multiplicity count in (y,yᴮ] for one prime class, divided by S². -/
def count (P : Classes ι) (j : ι) (B y : ℝ) (d : ℕ) :=
  (∑ p ∈ (Primes.factors P y d j).filter (fun p : ℕ ↦ (p:ℝ) ≤ y^B), (d.factorization p:ℝ)) / S y^2
/-- Logarithmically weighted count on the same interval divided by y. -/
def logged (P : Classes ι) (j : ι) (B y : ℝ) (d : ℕ) :=
  (∑ p ∈ (Primes.factors P y d j).filter (fun p : ℕ ↦ (p:ℝ) ≤ y^B), (d.factorization p:ℝ)*log (p:ℝ)) / y
/-- Probability of absolute deviation at least ε under the indicated finite weights. -/
def outside (s : Finset ℕ) (w Z : ℕ → ℝ) (a ε : ℝ) :=
  (∑ d ∈ s with ε ≤ |Z d - a|, w d) / (∑ d ∈ s, w d)
/-- Both exponential rarity at scale S and convergence in probability. -/
def InProbability (l : Filter α) (Y : α → ℝ) (I : α → Finset ℕ) (w Z : α → ℕ → ℝ) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → Small l Y (fun i ↦ outside (I i) (w i) (Z i) a ε) ∧
    Tendsto (fun i ↦ outside (I i) (w i) (Z i) a ε) l (𝓝 0)
variable [Fintype ι] [Nonempty ι]
/-- Fraction of the total prime density supplied by one class. -/
def share (P : Classes ι) (j : ι) := P.b j / (∑ i, P.b i)
/-- Limits for the two counts in each class for every B at least one. -/
def Law (l : Filter α) (P : Classes ι) (Y : α → ℝ) (I : α → Finset ℕ) (w : α → ℕ → ℝ) :=
  ∀ B : ℝ, 1 ≤ B → ∀ j : ι,
    InProbability l Y I w (fun i ↦ count P j B (Y i)) (share P j * ((1-1/B^2)/2)) ∧
    InProbability l Y I w (fun i ↦ logged P j B (Y i)) (share P j * (1-1/B))
/-- Equation (distribution) at the sharp exponent for the second moment. -/
theorem law_moduli (hy : Tendsto Y l atTop) (hv : ∀ᶠ i in l, Valid (Y i) (Q i) (Z i) (T i))
    (hs : Sharp l Y (fun i ↦ observed P (Y i) (Q i) 0 (J i) (Z i) (T i) Set.univ)
      (2*√(∑ j, P.b j))) :
    Law l P Y (fun i ↦ Transition.selected P (Y i) (Q i) (J i) Set.univ)
      (fun i ↦ modulusWeight (Y i) (Q i) 0 (Z i) (T i)) := by sorry
/-- The same distribution for the squared moduli of a top eigenvector. -/
theorem law_indices (hy : Tendsto Y l atTop) (hj : ∀ᶠ i in l, SignChoice (J i))
    (ht : ∀ᶠ i in l, Top (Gram.restricted P (Y i) (J i) Set.univ) (M i)) :
    Law l P Y (fun i ↦ Gram.restricted P (Y i) (J i) Set.univ)
      (fun i d ↦ ‖M i d‖^2) := by sorry
end Concentration
/-! ## Heights, rational ratios and matrices on polynomial values -/
section
open Polynomial
variable {A I J : Finset ℚ} {D : ℝ}
/-- Absolute numerator of the reduced ratio v/u. -/
def topPart (v u : ℚ) : ℕ := (v/u).num.natAbs
/-- Maximum of numerator and denominator for a positive reduced ratio. -/
def height (v u : ℚ) : ℕ := max (topPart v u) (topPart u v)
/-- Reciprocal of the height. -/
def heightKernel (v u : ℚ) : ℝ := (height v u : ℝ)⁻¹
/-- Matrix of reciprocal heights on a finite set of rationals. -/
def heightMatrix (A : Finset ℚ) : Matrix A A ℂ :=
  Matrix.of (fun v u ↦ (heightKernel v.val u.val : ℂ))
/-- Powers 2/5 and 3/5 of the two cardinalities. -/
def mixedSize (I J : ℝ) := I ^ (2/5 : ℝ) * J ^ (3/5 : ℝ)
/-- Divisor fourth-moment series used at exponents greater than one. -/
def seriesMass (σ : ℝ) := ∑' n : ℕ, divisorCount n ^ 4 / (n : ℝ) ^ σ
/-- Explicit fourth-moment constant. -/
def fourthConstant := 8 * (16 * seriesMass (5/4) ^ 2 + seriesMass (3/2) ^ 2)
/-- Constant for a height shell. -/
def shellConstant := 1 + 16 * fourthConstant
/-- Absolute factor in the rectangular sum. -/
def crossConstant := 3 + 16 * shellConstant
/-- Absolute factor in the spectral bound. -/
def ratioConstant := 8192 * crossConstant
/-- Theorem 9.1. Mixed estimate for arbitrary two subsets. -/
theorem RatioBound.cross (h : RatioBound A D) (hi : I ⊆ A) (hj : J ⊆ A) :
    ∑ v ∈ I, ∑ u ∈ J, heightKernel v u ≤
      crossConstant * √D * mixedSize I.card J.card := by sorry
/-- Theorem 9.1. Height matrix bound with square-root dependence on D. -/
theorem RatioBound.height_norm (h : RatioBound A D) :
    ‖heightMatrix A‖ ≤ ratioConstant * √D := by sorry
section
variable [Fintype ι] [DecidableEq ι] {V : ι → ℕ} {C : ℝ}
/-- Theorem 9.1. GCD bound on any comparable list of distinct natural numbers from the set. -/
theorem RatioBound.gcd_norm (h : RatioBound A D) (hinj : Function.Injective V)
    (hs : ∀ a, (V a : ℚ) ∈ A) {U : ℝ} (hc : 1 ≤ C)
    (hv : ∀ a, U ≤ (V a : ℝ) ∧ (V a : ℝ) ≤ C*U) :
    ‖gcdMatrix V‖ ≤ ratioConstant * √(C*D) := by sorry
end
/-- Integer value of the polynomial at a natural argument. -/
def intValue (P : ℤ[X]) (n : ℕ) := P.eval (n : ℤ)
/-- Set of natural arguments in (Y, 2Y]. -/
def dyad (Y : ℝ) : Finset ℕ := Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊
/-- Positive polynomial value divided by a common divisor in the range of use. -/
def dividedValue (P : ℤ[X]) (d n : ℕ) := (intValue P n).toNat / d
/-- Index map on the chosen subset of arguments. -/
def dividedIndex (P : ℤ[X]) (d : ℕ) (S : Finset ℕ) (n : S) :=
  dividedValue P d n.val
/-- Pairs of arguments with a specified ratio of values. -/
def quotientPairs (P : ℤ[X]) (Y w : ℝ) :=
  (dyad Y ×ˢ dyad Y).filter fun t ↦ (intValue P t.1 : ℝ) / intValue P t.2 = w
/-- Product of divisor powers of the reduced ratio components divided by the square root of their product. -/
def divisorKernel (a : ℝ) (m n : ℕ) :=
  let u := topPart m n
  let v := topPart n m
  divisorCount u ^ a * divisorCount v ^ a / √((u : ℝ) * v)
/-- Complex matrix formed from the divisor kernel. -/
def divisorMatrix (a : ℝ) (V : ι → ℕ) : Matrix ι ι ℂ :=
  Matrix.of (fun i j ↦ (divisorKernel a (V i) (V j) : ℂ))
/-- Explicit log exponent for the divisor-weighted matrix. -/
def logExponent (a : ℝ) : ℕ := 2^⌈2*a⌉₊
variable {P : ℤ[X]}
/-- Lemma 9.3. Uniformly bounded multiplicity of every positive ratio except one. -/
theorem ratio_pairs (h : AdmissiblePoly P) :
    ∃ D : ℕ, ∀ᶠ Y : ℝ in atTop, ∀ w : ℝ, 0 < w → w ≠ 1 →
      (quotientPairs P Y w).card ≤ D := by sorry
/-- Theorem 9.2. Both norm bounds, also on subsets after division by any common divisor. -/
theorem polynomial_norm {P : ℤ[X]} (hp : AdmissiblePoly P) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ → ℝ, (∀ a, 0 < C a) ∧
      ∀ᶠ Y : ℝ in atTop, ∀ S : Finset ℕ, S ⊆ dyad Y → ∀ d : ℕ, 0 < d →
        (∀ n ∈ S, (d : ℤ) ∣ intValue P n) →
          Function.Injective (dividedIndex P d S) ∧
          (∀ i, 0 < dividedIndex P d S i) ∧
          ‖gcdMatrix (dividedIndex P d S)‖ ≤ B ∧
          ∀ a : ℝ, 0 < a → ‖divisorMatrix a (dividedIndex P d S)‖ ≤ C a * log Y ^ logExponent a := by sorry
end
/-! ## Restricted conductor sums and shifted powers -/
/-- Difference of the two cutoff indicators for conductor f and denominator d. -/
def sign (F D : ℝ) (f d : ℕ) : ℂ :=
  (if (d:ℝ) ≤ D then 1 else 0) - (if (f:ℝ) ≤ F then 1 else 0)
/-- Dyadic left endpoints covering the divisors of q in the full modulus range. -/
def Proj.bands (Q : ℝ) := dyadCover 1 (2*Q)
/-- Signed character coefficient at additive frequency k. -/
def Proj.coeff (q c : ℕ) (F D : ℝ) (n k : ℕ) (χ : DC q) :=
  sign F D χ.conductor (denom q k) * zeta c n χ * coef χ k
namespace Restricted
open Proj
variable {X M N F D Q K H : ℝ} {e q : ℕ} {A : Set ℕ} {B : Finset ℕ} {z : Data} {u : Region}
/-- Denominators dividing q and divisible by f. -/
def dens (q f : ℕ) := q.divisors.filter (f ∣ ·)
/-- Divisors of q in the permitted conductor set. -/
def kept (A : Set ℕ) (q : ℕ) := q.divisors.filter (· ∈ A)
/-- Contribution of an exact conductor and denominator before division by q. -/
def atom (q c : ℕ) (F D : ℝ) (f d m n : ℕ) :=
  ∑ k ∈ range q with denom q k = d, conj (ray q k m) *
    ∑ χ : DC q with χ.conductor = f, coeff q c F D n k χ
/-- Sum over the retained conductors and all compatible denominators. -/
def numerator (A : Set ℕ) (q c : ℕ) (F D : ℝ) (m n : ℕ) :=
  ∑ f ∈ kept A q, ∑ d ∈ dens q f, atom q c F D f d m n
/-- Restricted bilinear sum with its original region and normalization. -/
def Tsum (A : Set ℕ) (z : Data) (u : Region) (F D : ℝ) (q : ℕ) :=
  domain z.β (u.I q) (u.J q) (u.h q)
    (fun m n ↦ z.α q m * numerator A q (z.c q) F D m n) / (q:ℂ)
/-- Retaining every conductor recovers the discrepancy exactly. -/
theorem Tsum_univ [NeZero q] (hc : (z.c q).Coprime q) (u : Region) (F D : ℝ) :
    Tsum Set.univ z u F D q = discrepancy z u F D q := by sorry
/-- Ratio multiplicity bound on a finite set of positive integers. -/
def bounded (A : Finset ℕ) (K : ℝ) :=
  RatioBound (A.image (fun i : ℕ ↦ (i:ℚ))) K
/-- Permitted conductors in one dyad, truncated at the largest possible modulus. -/
def retained (A : Set ℕ) (Q R : ℝ) :=
  (box R).filter (fun f : ℕ ↦ f ∈ A ∧ (f:ℝ) ≤ 2*Q)
/-- The ratio condition holds on the moduli or on each dyad of permitted conductors. -/
def sparse (A : Set ℕ) (B : Finset ℕ) (Q K : ℝ) :=
  bounded B K ∨ ∀ R ∈ bands Q, bounded (retained A Q R) K
/-- Explicit log exponent after summing the interval and frequency layers. -/
def layerLoss (e : ℕ) := 2+(2+(3+(38+e)))
/-- Divisor-weighted squared norm of the second sequence. -/
def divNorm (N : ℝ) (β : ℕ → ℂ) :=
  ∑ n ∈ box N, divisorCount n * ‖β n‖^2
/-- Logarithm scaled to dominate the two fixed constants. -/
def allowance (K H X : ℝ) := max 1 (max K H) * logarithm X
/-- Proposition 9.4. Restricted moment under a logarithmic divisor norm assumption. -/
theorem polynomial_blocks (b : Parameters X M N Q F D)
    (hz : z.Ok M N Q) (hu : u.Ok M N Q)
    (hb : B ⊆ box Q) (hs : sparse A B Q K)
    (hd : divNorm N z.β ≤ H * logarithm X ^ e * N) :
    Q/X^2 * (∑ q ∈ B, ‖Tsum A z u F D q‖^2) ≤
      allowance K H X ^ (2 + layerLoss (e+1)) * (2 * target X N F D + 1/M) := by sorry
/-- Proposition 9.4 for coefficients bounded by one on the second interval. -/
theorem bounded_blocks (b : Parameters X M N Q F D)
    (hz : z.Ok M N Q) (hu : u.Ok M N Q)
    (hb : B ⊆ box Q) (hs : sparse A B Q K)
    (hβ : ∀ n ∈ box N, ‖z.β n‖ ≤ 1) :
    Q/X^2 * (∑ q ∈ B, ‖Tsum A z u F D q‖^2) ≤
      allowance K 2 X ^ (2 + layerLoss 3) * (2 * target X N F D + 1/M) := by sorry
end Restricted
namespace ShiftedPowers
open Restricted
variable {k : ℕ} {S : Finset ℕ} {R X M N Q F D : ℝ} {A : Set ℕ} {z : Data} {u : Region}
/-- The integer xᵏ+1. -/
def val (k x : ℕ) := x^k + 1
/-- Set of values of the shifted power at natural arguments. -/
def family (k : ℕ) : Set ℕ := Set.range (val k)
/-- Multiplicity at most one for nontrivial ratios on a dyad of arguments. -/
theorem bounded_arguments (hk : 2 ≤ k) (hr : 0 ≤ R) (hs : S ⊆ box R) :
    bounded (S.image (val k)) 1 := by sorry
/-- Multiplicity at most one on a dyad of values, independently of k at least two. -/
theorem bounded_values (hk : 2 ≤ k) (hr : 0 ≤ R) (hs : S ⊆ box R)
    (hf : ∀ n ∈ S, n ∈ family k) : bounded S 1 := by sorry
/-- Uniform norm bound on every subset of such a dyad of values. -/
theorem values_norm (hk : 2 ≤ k) (hr : 0 ≤ R) (hs : S ⊆ box R)
    (hf : ∀ n ∈ S, n ∈ family k) :
    ‖gcdMatrix (fun i : S ↦ i.val)‖ ≤ ratioConstant * √2 := by sorry
/-- The restricted estimate when the moduli or the retained conductors are shifted powers. -/
theorem power_blocks (hk : 2 ≤ k) (b : Parameters X M N Q F D) (hz : z.Ok M N Q)
    (hu : u.Ok M N Q) (hs : S ⊆ box Q)
    (hf : (∀ q ∈ S, q ∈ family k) ∨ A ⊆ family k)
    (hβ : ∀ n ∈ box N, ‖z.β n‖ ≤ 1) :
    Q/X^2 * (∑ q ∈ S, ‖Tsum A z u F D q‖^2) ≤
      allowance 1 2 X ^ (2 + layerLoss 3) * (2 * target X N F D + 1/M) := by sorry
end ShiftedPowers
/-! ## Exact denominator law and weighted sieves -/
namespace PrimeLaw
/-- Prime divisors of q absent from f. -/
def extra (q f : ℕ) := q.primeFactors \ f.primeFactors
/-- Probability of selecting exactly S by independent inclusion with probabilities 1/p. -/
def mass (E S : Finset ℕ) :=
  (∏ p ∈ S, (p:ℝ)⁻¹) * ∏ p ∈ E \ S, (1 - (p:ℝ)⁻¹)
/-- Denominator f multiplied by the primes in S. -/
def value (f : ℕ) (S : Finset ℕ) := f * ∏ p ∈ S, p
/-- Probability of a denominator strictly larger than D. -/
def above (q f : ℕ) (D : ℝ) :=
  ∑ S ∈ (extra q f).powerset with D < (value f S : ℝ), mass (extra q f) S
end PrimeLaw
section
variable {q m n : ℕ} [NeZero q] {c : ℤ}
/-- Reduced denominator of k/q. -/
def reducedDen (q k : ℕ) := q / q.gcd k
/-- Character summand for an integer class. -/
def unitTerm (c : ℤ) (b : ℕ) (χ : DC q) := conj (χ c) * χ b
/-- Kernel after subtracting the low conductors. -/
def condKernel (q : ℕ) (c : ℤ) (F : ℝ) (m n : ℕ) : ℂ :=
  (if (c : ZMod q) = ↑(m*n) then 1 else 0) -
    (∑ χ : DC q with (χ.conductor:ℝ) ≤ F, unitTerm c (m*n) χ) / (q.totient:ℂ)
/-- Difference between c/n and m modulo q when n is a unit. -/
def offset (q : ℕ) (c : ℤ) (m n : ℕ) : ℤ := c * n.gcdA q - m
/-- Additive Fourier summand. -/
def additiveTerm (q : ℕ) (z : ℤ) (k : ℕ) := FreeNumerator.phase (k * (z / (q:ℝ)))
/-- Kernel after keeping high denominators. -/
def denKernel (q : ℕ) (c : ℤ) (D : ℝ) (m n : ℕ) : ℂ :=
  if n.Coprime q then
    (∑ k ∈ range q with D < (reducedDen q k : ℝ), additiveTerm q (offset q c m n) k) / (q:ℂ)
  else 0
/-- Difference of the two kernels. -/
def kernel (q : ℕ) (c : ℤ) (F D : ℝ) (m n : ℕ) :=
  condKernel q c F m n - denKernel q c D m n
/-- High conductor indicator minus the high denominator probability. -/
def multiplier (q : ℕ) (F D : ℝ) (f : ℕ) : ℝ :=
  (if F < (f:ℝ) then 1 else 0) - PrimeLaw.above q f D
/-- Lemma 3.1. Exact character multiplier on unit products. -/
theorem kernel_law (hc : IsUnit (c : ZMod q)) (hu : (m*n).Coprime q) (F D : ℝ) :
    kernel q c F D m n =
      (q.totient:ℂ)⁻¹ * ∑ χ : DC q, (multiplier q F D χ.conductor : ℂ) *
        conj (χ c) * χ ↑(m*n) := by sorry
end
section
variable {f k : ℕ}
/-- Divisors up to the k-th root. -/
def little (f k : ℕ) := f.divisors.filter fun d ↦ d ^ k ≤ f
/-- Divisor concentration estimate with constant 2 to the power k minus one. -/
theorem little_divisor_strong (hf : 0 < f) (hk : 0 < k) :
    divisorCount f ≤ 2 ^ (k-1) * ∑ d ∈ little f k, divisorCount d ^ k := by sorry
end
namespace Grids
variable {κ : Type*} {T : Finset κ} {J : κ → Finset ℕ} {α : ℕ → ℂ}
variable {M Y ε : ℝ} {a q : ℕ}
/-- Disjoint coefficient intervals with a common square sum bound. Arbitrary subsets suffice. -/
structure Chunks (M : ℝ) (α : ℕ → ℂ) (T : Finset κ) (J : κ → Finset ℕ) : Prop where
  size : 1 ≤ M
  sub : ∀ i ∈ T, J i ⊆ box M
  disjoint : Set.PairwiseDisjoint ↑T J
  coeff : ∑ m ∈ box M, ‖α m‖^2 ≤ M
/-- Negative-frequency sum on one piece. -/
def transform (α : ℕ → ℂ) (J : Finset ℕ) (ξ : ℝ) :=
  ∑ m ∈ J, α m * FreeNumerator.phase (-(m*ξ))
/-- Sum of squares over the reduced grid and the pieces. -/
def block (α : ℕ → ℂ) (T : Finset κ) (J : κ → Finset ℕ) (d : ℕ) :=
  ∑ b ∈ units d, ∑ i ∈ T, ‖transform α (J i) (b/d)‖^2
/-- Weighted sum over the active divisors in one dyad. -/
def A (q : ℕ) (Y : ℝ) (W : ℕ → ℝ) (α : ℕ → ℂ) (T : Finset κ) (J : κ → Finset ℕ) :=
  ∑ d ∈ q.divisors with d ∈ box Y, (W (q/d))⁻¹ * block α T J d
/-- Lemma 4.1. Uniform grid bound with no logarithmic loss. -/
theorem grid_cover (h : Chunks M α T J) (hq : 0 < q) (hy : 0 ≤ Y)
    (hε : 0 ≤ ε) (ha : 2 ≤ a) (hx : 1 ≤ 2^a * ε) :
    A q Y (fun s ↦ divisorCount s ^ a) α T J ≤
      (56*M + 8*Y*(q:ℝ)^ε)*M := by sorry
end Grids
namespace Sieve
variable {κ : Type*} {T : Finset κ} {I : ℕ → κ → Finset ℕ} {β : ℕ → ℂ}
variable {X R Q N : ℝ} {W Z : ℕ → ℝ} {k q : ℕ}
/-- Character sum on one interval. -/
def twistI (β : ℕ → ℂ) (I : Finset ℕ) (χ : DC q) : ℂ :=
  ∑ n ∈ I, β n * χ n
/-- Sum of squares over the characters of exact conductor f. -/
def packetSq (β : ℕ → ℂ) (I : Finset ℕ) (f q : ℕ) :=
  ∑ χ : DC q with χ.conductor = f, ‖twistI β I χ‖^2
/-- Character mean restricted to the indicated moduli, with weights on conductor and quotient. -/
def restricted (A : ℕ → Prop) [DecidablePred A] (Q R : ℝ) (W w : ℕ → ℝ)
    (β : ℕ → ℂ) (T : Finset κ) (I : ℕ → κ → Finset ℕ) :=
  ∑ q ∈ box Q with A q, ∑ f ∈ box R with f ∣ q, w f *
    (W (q/f) * ∑ i ∈ T, packetSq β (I q i) f q)
/-- Nonnegative submultiplicative weight on the quotient. -/
structure Weight (w : ℕ → ℝ) : Prop where
  nn : ∀ {a : ℕ}, 0 < a → 0 ≤ w a
  sub : ∀ {a b : ℕ}, 0 < a → 0 < b → w (a*b) ≤ w a * w b
/-- Positive completely multiplicative weight. -/
structure Tilt (Z : ℕ → ℝ) : Prop where
  pos : ∀ {a : ℕ}, 0 < a → 0 < Z a
  mul : ∀ {a b : ℕ}, 0 < a → 0 < b → Z (a*b) = Z a * Z b
/-- Euler product of the tilt over the distinct primes dividing s. -/
def localCost (Z : ℕ → ℝ) (s : ℕ) := ∏ p ∈ s.primeFactors, (1 + (Z p)⁻¹)
/-- Adjusted quotient weight. -/
def E (W Z : ℕ → ℝ) (s : ℕ) := W s * localCost Z s
/-- First arithmetic factor in the induction bound. -/
def D₁ (X : ℝ) (W Z : ℕ → ℝ) := ∑ s ∈ upto (2*X), E W Z s / s
/-- Local divisor cost at a fixed integer. -/
def D₂At (W Z : ℕ → ℝ) (n : ℕ) :=
  ∑ g ∈ n.divisors with Squarefree g, Z g * E W Z g / g
/-- Maximum of the divisor cost up to twice the second length. -/
def D₂ (N : ℝ) (W Z : ℕ → ℝ) :=
  (insert 0 (upto (2*N))).sup' (insert_nonempty ..) (D₂At W Z)
section
variable {ν : Type*}
/-- Disjoint subintervals for each fixed modulus. -/
structure Separate (Y : ℝ) (s : Finset ν) (t : Finset κ) (A : ν → κ → Finset ℕ) : Prop where
  interval : ∀ a ∈ s, ∀ b ∈ t, Segment Y (A a b)
  uniq : ∀ a ∈ s, ∀ b ∈ t, ∀ c ∈ t, ∀ n ∈ A a b, n ∈ A a c → b = c
end
/-- Lengths, disjoint intervals and common coefficients of Lemma 3.2. -/
structure RangeData (X Q N R : ℝ) (β : ℕ → ℂ) (T : Finset κ)
    (I : ℕ → κ → Finset ℕ) : Prop where
  q : 0 < Q
  qx : Q ≤ X
  n : 1 ≤ N
  nx : N ≤ X
  r : 1/2 ≤ R
  rq : R ≤ 2*Q
  intervals : Separate N (box Q) T I
  coeff : l2 (box N) β^2 ≤ N
/-- Lemma 3.2 for the constant conductor weight. -/
theorem induction_one (A : ℕ → Prop) [DecidablePred A] (hW : Weight W)
    (hZ : Tilt Z) (h : RangeData X Q N R β T I) :
    restricted A Q R W (fun _ ↦ 1) β T I / Q ≤
      896 * (1+log (2*X))^2 * D₁ X W Z * D₂ N W Z * N^2 * (1/R+R/N) := by sorry
/-- Lemma 3.2 for the divisor weight in the power range. -/
theorem induction_tau (A : ℕ → Prop) [DecidablePred A] (hW : Weight W)
    (hZ : Tilt Z) (h : RangeData X Q N R β T I)
    (hk : 0 < k) (hn' : N ≤ R ^ (2 - (k:ℝ)⁻¹ : ℝ)) :
    restricted A Q R W divisorCount β T I / Q ≤
      (2048 * 2^(k-1) * 2^(2^k : ℕ)) * (1+log (2*X))^(2^k+2 : ℕ) *
        D₁ X W Z * D₂ N W Z * N^2 * (1/R+R/N) := by sorry
end Sieve
end Cutoffs
end
end
