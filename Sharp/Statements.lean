module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Int.ModEq
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Self-contained manuscript vocabulary -/

@[expose] public section

noncomputable section
open Finset MeasureTheory Filter Topology Real

namespace Sharp

open scoped Filter ComplexConjugate ENNReal

/-! All definitions used by the submission targets are collected here.
This file imports only Mathlib; in particular it has no access to the proofs. -/

namespace Paper

abbrev Circle := AddCircle (1 : ℝ)

def fourierCoeff (μ : Measure Circle) (r : ℤ) : ℂ :=
  ∫ x, fourier (-r) x ∂μ

def limitCorr {X : Type} [MeasurableSpace X] (R : Set ℕ) (μ : Measure X) (T : X ≃ᵐ X)
    (A : Set X) : ℝ :=
  limsup (fun r => μ.real (A ∩ (T : X → X)^[r] '' A)) (atTop ⊓ 𝓟 R)

def nicely (R : Set ℕ) (s : ℝ) : Prop :=
  R.Infinite ∧
    ∀ {X : Type} [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X)
      [IsProbabilityMeasure μ] (T : X ≃ᵐ X), MeasurePreserving T μ μ →
        ∀ A : Set X, MeasurableSet A → 0 < μ.real A → μ.real A ^ s ≤ limitCorr R μ T A

def strongly (R : Set ℕ) : Prop :=
  R.Infinite ∧
    ∀ {X : Type} [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X)
      [IsProbabilityMeasure μ] (T : X ≃ᵐ X), MeasurePreserving T μ μ →
        ∀ A : Set X, MeasurableSet A → 0 < μ.real A → 0 < limitCorr R μ T A

def vdc (R : Set ℕ) : Prop :=
  ∀ μ : Measure Circle, IsProbabilityMeasure μ →
    (∀ r ∈ R, fourierCoeff μ r = 0) → μ {0} = 0

def sharp (R : Set ℕ) (s : ℝ) : Prop :=
  0 ∉ R ∧ (∀ t : ℝ, nicely R t ↔ s ≤ t) ∧ ¬ vdc R ∧
    ∃ μ : ProbabilityMeasure Circle, μ.toMeasure.map (fun x => -x) = μ.toMeasure ∧
      (∀ r ∈ R, fourierCoeff μ r = 0) ∧ μ.toMeasure.real {0} = (s-2)/(2*(s-1))

/-! ### Boolean cube and its two averaging operators -/

abbrev V (n : ℕ) := Fin n → ZMod 2

section
variable {n : ℕ}

def distance (x y : V n) := #{i | x i ≠ y i}
def weight (x : V n) := #{i | x i ≠ 0}
def density (B : Finset (V n)) : ℝ := (#B : ℝ) / 2^n
def pairs (B : Finset (V n)) (d : ℕ) := (B ×ˢ B).filter fun z => distance z.1 z.2 = d
def probability (B : Finset (V n)) (d : ℕ) : ℝ :=
  (#(pairs B d) : ℝ) / (2^n * (n.choose d : ℝ))
def noise (ρ : ℝ) (f : V n → ℝ) (x : V n) : ℝ :=
  ∑ z : V n, (∏ i, if z i = 0 then (1+ρ)/2 else (1-ρ)/2) * f (x+z)
def sphere (d : ℕ) (f : V n → ℝ) (x : V n) : ℝ :=
  ∑ z : V n, (if weight z = d then 1/(n.choose d:ℝ) else 0) * f (x+z)
def bracket (f g : V n → ℝ) := (∑ x, f x * g x) / 2^n
def normP (p : ℝ) (f : V n → ℝ) : ℝ := ((∑ x, f x ^ p) / 2^n) ^ p⁻¹
def norm2 (f : V n → ℝ) : ℝ := √(bracket f f)
def errorOp (d : ℕ) (f : V n → ℝ) (x : V n) :=
  (sphere d f x + sphere (d+1) f x)/2 - noise (1 - 2*(d:ℝ)/n) f x
def eigen (n d k : ℕ) : ℝ :=
  ((1 - Polynomial.X : Polynomial ℝ)^k * (1 + Polynomial.X)^(n-k)).coeff d / n.choose d

end

/-! ### Inputs and quantities in Sections 2 and 3 -/

structure GoodBlock where
  n : ℕ
  d : ℕ
  p : ℝ
  ε : ℝ
  dp : 0 < d
  dn : d < n
  even : Even d
  big : 2 < p
  radius : (d:ℝ) = (1-1/p)*n
  error : 0 < ε
  bound : ∀ B : Finset (V n), 2 ^ (1-p) * density B ^ p - ε ≤ probability B d

def peak {Y : Type} [MeasurableSpace Y] (ν : Measure Y) (T : Y → Y) (A : Set Y)
    (D : Finset ℕ) (hD : D.Nonempty) :=
  D.sup' hD fun r => ν.real (A ∩ T^[r] ⁻¹' A)

structure Primes (n : ℕ) where
  q : Fin n → ℕ
  prime : ∀ i, Nat.Prime (q i)
  big : ∀ i, 2 < q i
  inj : Function.Injective q

def modulus {n : ℕ} (m : Primes n) := ∏ i, m.q i
def W {n : ℕ} (m : Primes n) : ℝ := ∑ i, 1/(1+Real.cos (π/m.q i))
def D {n : ℕ} (m : Primes n) (d : ℕ) : Set ℕ :=
  {r | 0 < r ∧ r < modulus m ∧
    (∀ i, (r:ℤ) ≡ 0 [ZMOD m.q i] ∨ (r:ℤ) ≡ 1 [ZMOD m.q i] ∨ (r:ℤ) ≡ -1 [ZMOD m.q i]) ∧
    #{i | ¬(r:ℤ) ≡ 0 [ZMOD m.q i]} = d}

def polynomial (L : ℕ) (a : ℤ → ℝ) (x : Circle) : ℝ :=
  (∑ k ∈ Finset.Icc (-(L:ℤ)) L, (a k:ℂ) * fourier k x).re
def coeff (P : Circle → ℝ) (r : ℤ) : ℂ :=
  ∫ x, fourier (-r) x * (P x : ℂ) ∂AddCircle.haarAddCircle
def regular (L : ℕ) (a : ℤ → ℝ) : Prop :=
  (∀ k, a (-k) = a k) ∧ a 0 = 1 ∧ ∀ x, 0 < polynomial L a x

def stage (L H : ℕ → ℕ) (a : ℕ → ℤ → ℝ) (m : ℕ) : Measure Circle :=
  AddCircle.haarAddCircle.withDensity fun x => ENNReal.ofReal
    (∏ j ∈ range m, polynomial (L j) (a j) ((H j : ℤ) • x))

def expansion (L H : ℕ → ℕ) (k : ℤ) (e : ℕ → ℤ) : Prop :=
  (∀ j, (e j).natAbs ≤ L j) ∧
    ∃ m, (∀ j, m ≤ j → e j = 0) ∧ (∑ j ∈ range m, e j * (H j : ℤ)) = k

/-! ### The Gaussian input and the group formulation in Appendix B -/

def positiveDefinite {G : Type} [AddGroup G] (c : G → ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (v : I → G), (Matrix.of (fun i j => c (v i - v j))).PosSemidef

def acts {G X : Type} [AddGroup G] [MeasurableSpace X]
    (μ : Measure X) (T : G → X → X) : Prop :=
  (∀ x, T 0 x = x) ∧ (∀ g h x, T (g+h) x = T g (T h x)) ∧
    ∀ g, MeasurePreserving (T g) μ μ

abbrev G₂ := ℕ →₀ ZMod 2
abbrev Dual₂ := ℕ → ZMod 2

def char₂ (g : G₂) (ω : Dual₂) : ℝ :=
  if (g.sum fun j a => a * ω j) = 0 then 1 else -1

def nice₂ (R : Set G₂) (s : ℝ) : Prop :=
  R.Infinite ∧
    ∀ {X : Type} [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X)
      [IsProbabilityMeasure μ] (T : G₂ → X → X), acts μ T →
        ∀ A : Set X, MeasurableSet A → 0 < μ.real A →
          μ.real A ^ s ≤ limsup (fun g => μ.real (A ∩ T g ⁻¹' A)) (cofinite ⊓ 𝓟 R)

def vdc₂ (R : Set G₂) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (T : G₂ → X → X), acts μ T →
      ∀ f : X → ℂ, MemLp f ∞ μ →
        (∀ g ∈ R, (∫ x, f (T g x) * conj (f x) ∂μ) = 0) → (∫ x, f x ∂μ) = 0

def sharp₂ (R : Set G₂) (s : ℝ) : Prop :=
  0 ∉ R ∧ (∀ t : ℝ, nice₂ R t ↔ s ≤ t) ∧ ¬ vdc₂ R ∧
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
      (μ : Measure X) (_ : IsProbabilityMeasure μ) (T : G₂ → X → X) (f : X → ℝ),
        acts μ T ∧ MemLp f ∞ μ ∧ MemLp f 2 μ ∧ eLpNorm f 2 μ = 1 ∧
        (∫ x, f x ∂μ) = √((s-2)/(2*(s-1))) ∧ 0 < (∫ x, f x ∂μ) ∧
        ∀ g ∈ R, (∫ x, f (T g x) * f x ∂μ) = 0

end Paper

end Sharp
