module

public import Lean.Elab.Tactic.NormCast
public import Lean.Elab.Tactic.Omega
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Schreier
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.Zorn
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Tactic
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.Neighborhood
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.ZPow
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Algebra.Semigroup
public import Mathlib.Topology.Clopen
public import Mathlib.Topology.Closure
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Topology.Order
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! Independent statements only. The review stubs are excluded from the proofs. -/

@[expose] public section
noncomputable section

namespace NilBohr
open Polynomial Matrix Function Set TopologicalSpace

def integerDistance (x : ℝ) : ℝ := |x - (round x : ℝ)|

inductive SpecialGP where
  | atom (coefficient : ℝ) (weight : ℕ) (positive : 0 < weight)
  | nest (coefficient : ℝ) (weight : ℕ) (positive : 0 < weight)
      (tail : SpecialGP)

namespace SpecialGP

def degree : SpecialGP → ℕ
  | atom _ w _ => w
  | nest _ w _ tail => w + tail.degree

def eval : SpecialGP → ℝ → ℝ
  | atom a w _, t => a * t ^ w
  | nest a w _ tail, t => a * t ^ w * (round (tail.eval t) : ℝ)

end SpecialGP

def OmitsColor {r : ℕ} (c : ℕ → Fin r) (a d k : ℕ) : Prop :=
  ∃ e : Fin r, ∀ j : ℕ, j < k → c (a + j * d) ≠ e

def TwoLarge (S : Set ℕ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ c : ℕ → Fin 2,
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
      ∀ j : ℕ, j < k → c (a + j * d) = c a

def NilBohrRecurrent (S : Set ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ P : Fin m → SpecialGP,
    ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 0 < d ∧ d ∈ S ∧
      ∀ i : Fin m, integerDistance ((P i).eval (d : ℝ)) < ε

def PolychromaticApproximation : Prop :=
  ∀ r m D : ℕ, 2 ≤ r → 0 < m → 0 < D →
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ P : Fin m → SpecialGP, (∀ i, (P i).degree ≤ D) →
        ∃ c : ℕ → Fin r,
          ∀ a d k : ℕ, 0 < a → 0 < d → k₀ ≤ k →
            OmitsColor c a d k →
              ∀ i : Fin m,
                integerDistance ((P i).eval (d : ℝ)) ≤ C / (k : ℝ) ^ (P i).degree

def ArbitrarilySmallPolychromaticApproximation : Prop :=
  ∀ r m D : ℕ, 2 ≤ r → 0 < m → 0 < D →
    ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ P : Fin m → SpecialGP, (∀ i, (P i).degree ≤ D) →
        ∃ c : ℕ → Fin r,
          ∀ a d k : ℕ, 0 < a → 0 < d → k₀ ≤ k →
            OmitsColor c a d k →
              ∀ i : Fin m,
                integerDistance ((P i).eval (d : ℝ)) ≤ ε / (k : ℝ) ^ (P i).degree

def APFree (A : Finset ℕ) (k : ℕ) : Prop :=
  ∀ a d : ℕ, 0 < a → 0 < d →
    (∀ j : ℕ, j < k → a + j * d ∈ A) → False

def RestrictedAPFree (A : Finset ℕ) (B : Set ℕ) (k : ℕ) : Prop :=
  ∀ a d : ℕ, 0 < a → 0 < d → d ∈ B →
    (∀ j : ℕ, j < k → a + j * d ∈ A) → False

def extremalNumber (Ω : Finset ℕ) (k : ℕ) : ℕ := by
  classical
  exact (Ω.powerset.filter fun A => APFree A k).sup Finset.card

def restrictedExtremalNumber (Ω : Finset ℕ) (B : Set ℕ) (k : ℕ) : ℕ := by
  classical
  exact (Ω.powerset.filter fun A => RestrictedAPFree A B k).sup Finset.card

def approximationNeighborhood {m : ℕ} (P : Fin m → SpecialGP)
    (c : ℝ) (k : ℕ) : Set ℕ :=
  {d | 0 < d ∧ ∀ i, integerDistance ((P i).eval (d : ℝ)) ≤
    c / (k : ℝ) ^ (P i).degree}

def UpperDensityAtLeast (A : Set ℕ) (δ : ℝ) : Prop := by
  classical
  exact ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ,
    ∃ N : ℕ, N₀ ≤ N ∧ 0 < N ∧
      δ - ε ≤ ((Finset.Icc 1 N).filter fun n => n ∈ A).card / (N : ℝ)

def DensityLarge (S : Set ℕ) (δ : ℝ) : Prop :=
  ∀ A : Set ℕ, UpperDensityAtLeast A δ → ∀ k : ℕ, 2 ≤ k →
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
      ∀ j : ℕ, j < k → a + j * d ∈ A

def densityRatio (A : Set ℕ) (N : ℕ) : ℝ := by
  classical
  exact ((Finset.Icc 1 N).filter fun n => n ∈ A).card / (N : ℝ)

def upperDensity (A : Set ℕ) : ℝ :=
  Filter.limsup (densityRatio A) Filter.atTop

def BohrRecurrent (S : Set ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ α : Fin m → ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ d : ℕ, 0 < d ∧ d ∈ S ∧ ∀ i, integerDistance (α i * (d : ℝ)) < ε

def IsIntegralReal (x : ℝ) : Prop := ∃ z : ℤ, (z : ℝ) = x

namespace WeightedMatrices

variable {n : ℕ}

def Upper {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j, j < i → A i j = 0

def DegreeBound (a : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ[X]) : Prop :=
  ∀ i j, (A i j).natDegree ≤ a j - a i

def extract (a : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ[X]) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (A i j).coeff (a j - a i)

def dilate (a : Fin n → ℕ) (u : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => u ^ (a j - a i) * A i j

def affine (A : Matrix (Fin n) (Fin n) ℝ[X]) (b q : ℝ) :
    Matrix (Fin n) (Fin n) ℝ[X] :=
  fun i j => (A i j).comp (C q * X + C b)

end WeightedMatrices

open WeightedMatrices

namespace PolynomialRounding

variable {n : ℕ}

def UnitUpper {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  Upper A ∧ ∀ i, A i i = 1

def evalMat (A : Matrix (Fin n) (Fin n) ℝ[X]) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => (A i j).eval t

def IntegralMatrix (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, IsIntegralReal (A i j)

def IntegerValued (A : Matrix (Fin n) (Fin n) ℝ[X]) : Prop :=
  ∀ z : ℤ, IntegralMatrix (evalMat A (z : ℝ))

end PolynomialRounding

open PolynomialRounding

namespace SizeFunction

variable {n : ℕ}

abbrev Lattice (n : ℕ) :=
  {C : Matrix (Fin n) (Fin n) ℝ // UnitUpper C ∧ IntegralMatrix C}

abbrev Unitriangular (n : ℕ) := {A : Matrix (Fin n) (Fin n) ℝ // UnitUpper A}

def energy (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then (A i j) ^ 2 else 0

def size (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ⨅ C : Lattice n, energy (A * C.val)

end SizeFunction

namespace LastColumn

def nested : List ℝ → ℝ
  | [] => 1
  | x :: xs => x * (round (nested xs) : ℝ)

end LastColumn

namespace CanonicalRepresentative

variable {n : ℕ}

def InUnitBox (lo A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, i < j → A i j ∈ Set.Ico (lo i j) (lo i j + 1)

end CanonicalRepresentative

namespace MatrixDecoding

def edge {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i.succ = Fin.last n then x i else -x i

def band {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => Fin.lastCases (if j = Fin.last n then 1 else 0)
    (fun k => (if j = k.castSucc then 1 else 0) +
      (if j = k.succ then edge x k else 0)) i

def realMatrix {n : ℕ} (γ : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (γ i j : ℝ)

end MatrixDecoding

namespace ExampleThree

def centered (x : ℝ) : ℝ := x - (round x : ℝ)

def input (x y z : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -x, 0, 0;
     0, 1, -y, 0;
     0, 0, 1, z;
     0, 0, 0, 1]

def correction (x y z : ℝ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, -round (-x), -round (x * (round (-y) : ℝ)),
       -round (x * (round (y * (round z : ℝ)) : ℝ));
     0, 1, -round (-y), -round (y * (round z : ℝ));
     0, 0, 1, -round z;
     0, 0, 0, 1]

def residual (x y z : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, centered (-x), centered (x * (round (-y) : ℝ)),
       centered (x * (round (y * (round z : ℝ)) : ℝ));
     0, 1, centered (-y), centered (y * (round z : ℝ));
     0, 0, 1, centered z;
     0, 0, 0, 1]

end ExampleThree

def RLarge (S : Set ℕ) (r : ℕ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ c : ℕ → Fin r,
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
      ∀ j : ℕ, j < k → c (a + j * d) = c a

def ForwardMinimal {X : Type*} [TopologicalSpace X] (T : X → X) : Prop :=
  ∀ x : X, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ n : ℕ, 0 < n ∧ T^[n] x ∈ U

def multipleReturns {X : Type*} (T : X → X) (U : Set X) (ℓ : ℕ) : Set ℕ :=
  {d | 0 < d ∧ ∃ x : X, ∀ j : ℕ, j ≤ ℓ → T^[j * d] x ∈ U}

def ClopenRecurrence (S : Set ℕ) (r : ℕ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [Nonempty X] (T : X ≃ₜ X), ForwardMinimal T →
    ∀ U : Fin r → Set X, (∀ i, IsClopen (U i)) → (∀ x, ∃ i, x ∈ U i) →
      ∀ ℓ : ℕ, 0 < ℓ → ∃ i, (S ∩ multipleReturns T (U i) ℓ).Nonempty

def Syndetic (S : Set ℕ) : Prop :=
  ∃ b : ℕ, ∀ a : ℕ, 0 < a → ∃ j ≤ b, a + j ∈ S

def Thick (S : Set ℕ) : Prop :=
  ∀ b : ℕ, ∃ a : ℕ, 0 < a ∧ ∀ j ≤ b, a + j ∈ S

def PiecewiseSyndetic (S : Set ℕ) : Prop :=
  ∃ B C : Set ℕ, Syndetic B ∧ Thick C ∧ S = B ∩ C

def VanDerWaerdenLarge (S : Set ℕ) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ k : ℕ, 2 ≤ k → ∀ c : ℕ → Fin r,
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
      ∀ j : ℕ, j < k → c (a + j * d) = c a

def offThree : Set ℕ := {n | n % 3 ≠ 0}

def offTwo : Set ℕ := {d | d % 2 ≠ 0}

def specialNeighborhood {m : ℕ} (P : Fin m → SpecialGP) (ρ : ℝ) : Set ℕ :=
  {d | 0 < d ∧ ∀ i, integerDistance ((P i).eval (d : ℝ)) < ρ}

namespace TopologicalReturnTimes

variable {X : Type*} [TopologicalSpace X]

def returnTimes (T : X → X) (x : X) (U : Set X) : Set ℕ :=
  {n | 0 < n ∧ (T^[n]) x ∈ U}

def HasSpecialReturnNeighborhoods (T : X → X) (x : X) : Prop :=
  ∀ V : Set X, IsOpen V → x ∈ V →
    ∃ m : ℕ, 0 < m ∧ ∃ P : Fin m → SpecialGP,
      ∃ ρ : ℝ, 0 < ρ ∧ specialNeighborhood P ρ ⊆ returnTimes T x V

end TopologicalReturnTimes

namespace TriangularReturns

variable {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def PolynomialEntries (A : ℕ → Mat n) : Prop :=
  ∀ i j, ∃ p : ℝ[X], ∀ d : ℕ, A d i j = p.eval (d : ℝ)

end TriangularReturns

open TriangularReturns SizeFunction

namespace NilSystems

def HasPolynomialCoordinates {X : Type} [TopologicalSpace X] (T : X → X) (x : X) : Prop :=
  ∃ (q n : ℕ) (A : ℕ → Mat n) (F : X → ℝ),
    0 < q ∧ PolynomialEntries A ∧ (∀ d, UnitUpper (A d)) ∧ A 0 = 1 ∧
    Continuous F ∧ (∀ y, F y = 0 → y = x) ∧ ∀ d, F (T^[q*d] x) = size (A d)

end NilSystems

namespace Alweiss

def PhaseSet (α : ℕ → ℝ) : Set ℕ :=
  {d | 0 < d ∧ ∃ (i : ℕ) (z : ℕ → ℤ) (w : ℕ → ℝ),
    (∀ j, (d : ℝ) * α j = w j + (z j : ℝ)) ∧
    |w i + 1 / 100| ≤ 1 / 1000000 ∧
    (∀ j, j ≠ i → |w j| ≤ 1 / 1000000) ∧
    ∀ s : Finset ℕ, ∑ j ∈ s, |w j| ≤ 1 / 32}

end Alweiss

namespace PaperDilation

def dilation (D W : ℕ) : ℕ :=
  D.factorial * (Finset.Icc 1 W).lcm id

end PaperDilation

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def LinearLifting (T : X ≃ₜ X) (π : X → Y) : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : ι → ℕ), Injective p →
    ∀ V : ι → Set X, (∀ i, IsOpen (V i)) →
      (∃ y, ∀ i, y ∈ interior (π '' V i)) →
        ∃ t : ℕ, ∃ x : X, ∀ i, T^[p i * t] x ∈ V i

structure FactorMap (T : X ≃ₜ X) (R : Y ≃ₜ Y) (π : X → Y) : Prop where
  cont : Continuous π
  onto : Surjective π
  intertwine : Semiconj π T R

end

namespace ProLimits

abbrev SystemClass := ∀ (X : Type) [TopologicalSpace X], (X ≃ₜ X) → Prop

structure Stage where
  X : Type
  [top : TopologicalSpace X]
  [compact : CompactSpace X]
  [metric : MetrizableSpace X]
  T : X ≃ₜ X

end ProLimits

attribute [instance] ProLimits.Stage.top ProLimits.Stage.compact ProLimits.Stage.metric
open ProLimits

namespace ProLimits

structure Presentation (K : SystemClass) {X : Type} [TopologicalSpace X] (T : X ≃ₜ X) where
  stage : ℕ → Stage
  belongs : ∀ i, K (stage i).X (stage i).T
  bond : ∀ i, (stage (i+1)).X → (stage i).X
  bondCont : ∀ i, Continuous (bond i)
  bondOnto : ∀ i, Function.Surjective (bond i)
  bondComm : ∀ i, Function.Semiconj (bond i) (stage (i+1)).T (stage i).T
  p : ∀ i, X → (stage i).X
  cont : ∀ i, Continuous (p i)
  comm : ∀ i, Function.Semiconj (p i) T (stage i).T
  compat : ∀ i x, bond i (p (i+1) x) = p i x
  separate : ∀ x y, (∀ i, p i x = p i y) → x = y
  realize : ∀ z : ∀ i, (stage i).X, (∀ i, bond i (z (i+1)) = z i) →
    ∃ x, ∀ i, p i x = z i

def IsPro (K : SystemClass) : SystemClass := fun _ _ T => Nonempty (Presentation K T)

def Pointwise (K : SystemClass) (S : Set ℕ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [Nonempty X] (T : X ≃ₜ X), K X T → ForwardMinimal T →
    ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U → ∃ d ∈ S, 0 < d ∧ T^[d] x ∈ U

def Multiple (K : SystemClass) (S : Set ℕ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [Nonempty X] (T : X ≃ₜ X), K X T → ForwardMinimal T →
    ∀ U : Set X, IsOpen U → U.Nonempty → ∀ ℓ : ℕ, 0 < ℓ →
      (S ∩ multipleReturns T U ℓ).Nonempty

end ProLimits

open scoped Manifold ContDiff

namespace NilSystems

structure Nilrotation where
  E : Type
  [norm : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [dimension : FiniteDimensional ℝ E]
  G : Type
  [group : Group G]
  [top : TopologicalSpace G]
  [hausdorff : T2Space G]
  [secondCountable : SecondCountableTopology G]
  [charts : ChartedSpace E G]
  [lie : LieGroup 𝓘(ℝ, E) ∞ G]
  [nilpotent : Group.IsNilpotent G]
  Γ : Subgroup G
  [discrete : DiscreteTopology Γ]
  [cocompact : CompactSpace (G ⧸ Γ)]
  g : G

end NilSystems

namespace NilSystems
attribute [instance] Nilrotation.norm Nilrotation.space Nilrotation.dimension
  Nilrotation.group Nilrotation.top Nilrotation.hausdorff Nilrotation.secondCountable
  Nilrotation.charts Nilrotation.lie Nilrotation.nilpotent Nilrotation.discrete
  Nilrotation.cocompact
end NilSystems

namespace NilSystems

def IsNil : SystemClass := fun X _ T =>
  ∃ M : Nilrotation, ∃ e : X ≃ₜ (M.G ⧸ M.Γ), ∀ x, e (T x) = M.g • e x

end NilSystems

namespace NilSystems

def CoordinateInput : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [Nonempty X] (T : X ≃ₜ X), IsNil X T → ForwardMinimal T →
      ∀ x, HasPolynomialCoordinates T x

end NilSystems

namespace FiberRecurrence

variable {X ι : Type} [TopologicalSpace X]

def skew (T : X ≃ₜ X) (k : ι → ℤ) : (ι → X) ≃ₜ (ι → X) :=
  Homeomorph.piCongrRight fun i => T ^ k i

end FiberRecurrence

namespace Face

open FiberRecurrence
variable {X ι : Type} [TopologicalSpace X]

abbrev Cube (ι X : Type) := Finset ι → X

def face (T : X ≃ₜ X) (w : ι → ℤ) : Cube ι X ≃ₜ Cube ι X :=
  skew T (fun s => ∑ i ∈ s, w i)

def Q (T : X ≃ₜ X) (ι : Type) : Set (Cube ι X) :=
  closure {z | ∃ w : ι → ℤ, ∃ x : X, z = face T w (fun _ => x)}

end Face

namespace Face

abbrev V (n : ℕ) (X : Type) := Cube (Fin n) X

end Face

namespace Face

variable {X : Type} [TopologicalSpace X]

def cut (n : ℕ) (x y : X) : V n X := fun s => if s = ∅ then x else y

def Rel (T : X ≃ₜ X) (n : ℕ) (x y : X) : Prop := cut n x y ∈ Q T (Fin n)

end Face

def FiniteOrderInput (K : SystemClass) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [Nonempty X] (T : X ≃ₜ X), ForwardMinimal T →
      (∃ n : ℕ, 2 ≤ n ∧ ∀ x y, Face.Rel T n x y → x = y) → IsPro K X T

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

structure MaximalProFactor (K : SystemClass) (T : X ≃ₜ X) (R : Y ≃ₜ Y)
    (π : X → Y) : Prop extends FactorMap T R π where
  pro : IsPro K Y R
  maximal : ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z]
    (Q : Z ≃ₜ Z) (f : X → Z), FactorMap T Q f → IsPro K Z Q →
      ∃ g : Y → Z, FactorMap R Q g ∧ f = g ∘ π

end

namespace HKM

structure UniversalFactor (K : SystemClass) {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (T : X ≃ₜ X) (R : Y ≃ₜ Y)
    (π : X → Y) : Prop extends FactorMap T R π where
  pro : IsPro K Y R
  universal : ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z]
    (S : Z ≃ₜ Z) (p : X → Z), FactorMap T S p → IsPro K Z S →
      ∃ g : Y → Z, FactorMap R S g

end HKM

def HasMaximalFactors (K : SystemClass) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    (T : X ≃ₜ X), ForwardMinimal T →
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : MetrizableSpace Y)
      (R : Y ≃ₜ Y) (π : X → Y), MaximalProFactor K T R π

open TopologicalReturnTimes

def ArithmeticSystem : SystemClass := fun _ _ T => ∀ x, HasSpecialReturnNeighborhoods T x

namespace WeightedMatrices

variable {n : ℕ}

theorem upper_mul {R : Type*} [Semiring R]
    (A B : Matrix (Fin n) (Fin n) R) (hA : Upper A) (hB : Upper B) :
    Upper (A * B) := by
  intro i j hji
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k hk
  by_cases hki : k < i
  · rw [hA i k hki, zero_mul]
  · have hjk : j < k := lt_of_lt_of_le hji (le_of_not_gt hki)
    rw [hB k j hjk, mul_zero]

end WeightedMatrices

namespace PolynomialRounding

variable {n : ℕ}

theorem unitUpper_evalMat (A : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : UnitUpper A) (t : ℝ) : UnitUpper (evalMat A t) := by
  constructor
  · intro i j hji
    simp [evalMat, hA.1 i j hji]
  · intro i
    simp [evalMat, hA.2 i]

theorem unitUpper_mul {R : Type*} [Semiring R]
    (A B : Matrix (Fin n) (Fin n) R) (hA : UnitUpper A) (hB : UnitUpper B) :
    UnitUpper (A * B) := by
  refine ⟨upper_mul A B hA.1 hB.1, ?_⟩
  intro i
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [hA.2 i, hB.2 i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hki | hik
    · simp [hA.1 i k hki]
    · simp [hB.1 k i hik]
  · simp

theorem unitUpper_one {R : Type*} [Semiring R] :
    UnitUpper (1 : Matrix (Fin n) (Fin n) R) := by
  constructor
  · intro i j hji
    simp [ne_of_gt hji]
  · intro i
    simp

theorem mul_entry_sub_eq (A B C : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) (i j : Fin n)
    (hmatch : ∀ k, i < k → B k j = C k j) :
    (A * B) i j - B i j = (A * C) i j - C i j := by
  have hdiff : (A * B) i j - (A * C) i j = B i j - C i j := by
    simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp [hA.2 i]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hki | hik
      · simp [hA.1 i k hki]
      · simp [hmatch k hik]
    · simp
  linarith

end PolynomialRounding

namespace IsIntegralReal



theorem zero : IsIntegralReal 0 := ⟨0, by norm_num⟩

theorem intCast (z : ℤ) : IsIntegralReal (z : ℝ) := ⟨z, rfl⟩

theorem neg {x : ℝ} (hx : IsIntegralReal x) : IsIntegralReal (-x) := by
  rcases hx with ⟨a, rfl⟩
  exact ⟨-a, by push_cast; rfl⟩

end IsIntegralReal

namespace CanonicalRepresentative

variable {n : ℕ}

theorem shifted_floor_mem_Ico (x lo : ℝ) :
    x - (⌊x - lo⌋ : ℝ) ∈ Set.Ico lo (lo + 1) := by
  constructor
  · linarith [Int.floor_le (x - lo)]
  · linarith [Int.lt_floor_add_one (x - lo)]

theorem integralMatrix_one : IntegralMatrix (1 : Matrix (Fin n) (Fin n) ℝ) := by
  intro i j
  by_cases hij : i = j
  · simpa [Matrix.one_apply, hij] using IsIntegralReal.intCast (1 : ℤ)
  · simpa [Matrix.one_apply, hij] using IsIntegralReal.zero

theorem correction_exists (A lo : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ,
      UnitUpper C ∧ IntegralMatrix C ∧ InUnitBox lo (A * C) := by
  classical
  have hstage : ∀ g : ℕ, ∃ C : Matrix (Fin n) (Fin n) ℝ,
      UnitUpper C ∧ IntegralMatrix C ∧
      ∀ i j : Fin n, n ≤ i.val + g → i < j →
        (A * C) i j ∈ Set.Ico (lo i j) (lo i j + 1) := by
    intro g
    induction g with
    | zero =>
      refine ⟨1, unitUpper_one, integralMatrix_one, ?_⟩
      intro i j hrow hij
      have hi := i.isLt
      omega
    | succ g ih =>
      obtain ⟨C, hC, hiC, hbC⟩ := ih
      let C' : Matrix (Fin n) (Fin n) ℝ := fun i j =>
        if i.val + g + 1 = n then
          if i < j then - (⌊(A * C) i j - C i j - lo i j⌋ : ℝ) else C i j
        else C i j
      refine ⟨C', ?_, ?_, ?_⟩
      · constructor
        · intro i j hji
          simp only [C']
          split_ifs with hrow hij
          · exact (lt_asymm hij hji).elim
          · exact hC.1 i j hji
          · exact hC.1 i j hji
        · intro i
          simp [C', hC.2 i]
      · intro i j
        simp only [C']
        split_ifs with hrow hij
        · exact (IsIntegralReal.intCast _).neg
        · exact hiC i j
        · exact hiC i j
      · intro i j hrow hij
        have hmatch : ∀ k, i < k → C' k j = C k j := by
          intro k hik
          have hik' : i.val < k.val := hik
          have hk : ¬ k.val + g + 1 = n := by omega
          simp [C', hk]
        have hsplit := mul_entry_sub_eq A C' C hA i j hmatch
        by_cases hnew : i.val + g + 1 = n
        · have hc : C' i j = - (⌊(A * C) i j - C i j - lo i j⌋ : ℝ) := by
            simp [C', hnew, hij]
          rw [hc] at hsplit
          have heq : (A * C') i j =
              ((A * C) i j - C i j) -
                (⌊((A * C) i j - C i j) - lo i j⌋ : ℝ) := by linarith
          rw [heq]
          exact shifted_floor_mem_Ico _ _
        · have hc : C' i j = C i j := by simp [C', hnew]
          rw [hc] at hsplit
          have heq : (A * C') i j = (A * C) i j := by linarith
          rw [heq]
          exact hbC i j (by omega) hij
  obtain ⟨C, hC, hiC, hbC⟩ := hstage n
  exact ⟨C, hC, hiC, fun i j hij => hbC i j (by omega) hij⟩

end CanonicalRepresentative

namespace CanonicalRepresentative

variable {n : ℕ}

def chosenCorrection (A lo : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A) :
    Matrix (Fin n) (Fin n) ℝ := Classical.choose (correction_exists A lo hA)

def canonicalRep (A lo : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A) :
    Matrix (Fin n) (Fin n) ℝ := A * chosenCorrection A lo hA

end CanonicalRepresentative

open CanonicalRepresentative

namespace PaperMatrix

variable {n : ℕ}

def rep (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : UnitUpper A) (t : ℝ) :=
  canonicalRep (evalMat A t) (fun _ _ => -(1 / 2 : ℝ)) (unitUpper_evalMat A hA t)

end PaperMatrix

namespace MatrixPolynomialOscillation

abbrev OffDiagonal (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

end MatrixPolynomialOscillation

open MatrixPolynomialOscillation

namespace MatrixProduct

variable {m : ℕ} {n : Fin m → ℕ}

abbrev G (n : Fin m → ℕ) := ∀ s, Unitriangular (n s)

abbrev Γ (n : Fin m → ℕ) := ∀ s, Lattice (n s)

abbrev Coordinate (n : Fin m → ℕ) := Σ s, OffDiagonal (n s)

def ν (n : Fin m → ℕ) : ℕ := ∑ s, (n s).choose 2

def translate (A : G n) (C : Γ n) : G n :=
  fun s => ⟨(A s).val * (C s).val, unitUpper_mul _ _ (A s).property (C s).property.1⟩

def energy (A : G n) : ℝ := ∑ s, SizeFunction.energy (A s).val

def size (A : G n) : ℝ := ∑ s, SizeFunction.size (A s).val

end MatrixProduct

namespace MatrixProduct

variable {m : ℕ} {n : Fin m → ℕ}

abbrev Curves (n : Fin m → ℕ) := ∀ s, Matrix (Fin (n s)) (Fin (n s)) ℝ[X]

def curve (Q : Curves n) (hQ : ∀ s, UnitUpper (Q s)) (t : ℝ) : G n :=
  fun s => ⟨evalMat (Q s) t, unitUpper_evalMat _ (hQ s) t⟩

end MatrixProduct

namespace MatrixProduct

variable {m : ℕ} {n : Fin m → ℕ}

def entries (A : G n) (p : Coordinate n) : ℝ := (A p.1).val p.2.val.1 p.2.val.2

def Degrees (Q : Curves n) (D : ℕ) : Prop :=
  ∀ s i j, i < j → (Q s i j).natDegree ≤ D

end MatrixProduct

namespace MatrixProduct

variable {m : ℕ} {n : Fin m → ℕ}

abbrev Weights (n : Fin m → ℕ) := ∀ s, Fin (n s) → ℕ

end MatrixProduct

namespace MatrixProduct

variable {m : ℕ} {n : Fin m → ℕ}

def H (a : Weights n) : Set (Curves n) :=
  {A | (∀ s, UnitUpper (A s)) ∧ (∀ s, DegreeBound (a s) (A s))}

def reparam (A : Curves n) (b q : ℝ) : Curves n := fun s => affine (A s) b q

end MatrixProduct

open ProLimits WeightedMatrices PolynomialRounding SizeFunction CanonicalRepresentative
open PaperDilation MatrixDecoding ExampleThree TopologicalReturnTimes NilSystems Alweiss HKM

namespace Submission

/-- Theorem 1.4. -/
theorem twoLarge_one_frequency :
    ∀ {S : Set ℕ} (_hS : TwoLarge S)
    (α ε : ℝ) (_hε : 0 < ε),
    ∃ d : ℕ, 0 < d ∧ d ∈ S ∧ integerDistance (α * (d : ℝ)) < ε :=
  by sorry

/-- Theorem 1.5. -/
theorem twoLarge_bohrRecurrent :
    ∀ {S : Set ℕ} (_hS : TwoLarge S), BohrRecurrent S :=
  by sorry

/-- Theorem 1.7(i). -/
theorem twoLarge_nilBohrRecurrent :
    ∀ {S : Set ℕ} (_hS : TwoLarge S),
    NilBohrRecurrent S :=
  by sorry

/-- Theorem 1.8. -/
theorem densityLarge_limsup_nilBohrRecurrent :
    ∀ {S : Set ℕ} {δ : ℝ}
    (_hδpos : 0 < δ) (_hδone : δ < 1)
    (_hS : ∀ A : Set ℕ, δ ≤ upperDensity A → ∀ k : ℕ, 2 ≤ k →
      ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
        ∀ j : ℕ, j < k → a + j * d ∈ A), NilBohrRecurrent S :=
  by sorry

/-- Theorem 1.8. -/
theorem densityLarge_nilBohrRecurrent :
    ∀ {S : Set ℕ} {δ : ℝ}
    (_hδpos : 0 < δ) (_hδone : δ < 1) (_hS : DensityLarge S δ),
    NilBohrRecurrent S :=
  by sorry

/-- Theorem 1.9. -/
theorem polychromaticApproximation : PolychromaticApproximation :=
  by sorry

/-- Corollary 1.11. -/
theorem szemeredi_number_comparison :
    ∀ (ε c : ℝ) (_hε : 0 < ε) (_hc : 0 < c)
    (m D : ℕ) (_hm : 0 < m) (_hD : 0 < D),
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ P : Fin m → SpecialGP, (∀ i, (P i).degree ≤ D) →
        ∀ k : ℕ, k₀ ≤ k → ∀ Ω : Finset ℕ,
          extremalNumber Ω k ≤
            restrictedExtremalNumber Ω (approximationNeighborhood P c k) k ∧
          (restrictedExtremalNumber Ω (approximationNeighborhood P c k) k : ℝ) ≤
            (1 + ε) * (extremalNumber Ω k : ℝ) :=
  by sorry

/-- Lemma 3.1. -/
theorem degreeBound_mul :
    ∀ {n : ℕ} (a : Fin n → ℕ) (_ha : Monotone a)
    (A B : Matrix (Fin n) (Fin n) ℝ[X])
    (_hA : Upper A) (_hB : Upper B) (_hdA : DegreeBound a A) (_hdB : DegreeBound a B),
    DegreeBound a (A * B) :=
  by sorry

/-- Lemma 3.1. -/
theorem extract_mul :
    ∀ {n : ℕ} (a : Fin n → ℕ) (_ha : Monotone a)
    (A B : Matrix (Fin n) (Fin n) ℝ[X])
    (_hA : Upper A) (_hB : Upper B) (_hdA : DegreeBound a A) (_hdB : DegreeBound a B),
    extract a (A * B) = extract a A * extract a B :=
  by sorry

/-- Lemma 3.1. -/
theorem dilate_mul :
    ∀ {n : ℕ} (a : Fin n → ℕ) (_ha : Monotone a) (u : ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (_hA : Upper A) (_hB : Upper B),
    dilate a u (A * B) = dilate a u A * dilate a u B :=
  by sorry

/-- Lemma 3.1. -/
theorem dilate_inv :
    ∀ {n : ℕ} (a : Fin n → ℕ) (u : ℝ) (_hu : u ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ),
    dilate a u⁻¹ (dilate a u A) = A :=
  by sorry

/-- Lemma 3.1. -/
theorem degreeBound_affine :
    ∀ {n : ℕ} (a : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ[X])
    (_hA : DegreeBound a A) (b q : ℝ), DegreeBound a (affine A b q) :=
  by sorry

/-- Lemma 3.1. -/
theorem extract_affine :
    ∀ {n : ℕ} (a : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ[X])
    (_hA : DegreeBound a A) (b q : ℝ) (_hq : q ≠ 0),
    extract a (affine A b q) = dilate a q (extract a A) :=
  by sorry

/-- Lemma 3.1. -/
theorem extract_constant :
    ∀ {n : ℕ} (a : Fin n → ℕ) (_ha : StrictMono a)
    (A : Matrix (Fin n) (Fin n) ℝ) (_hA : Upper A) (_hdiag : ∀ i, A i i = 1),
    extract a (fun i j => C (A i j)) = 1 :=
  by sorry

/-- Lemma 3.1. -/
theorem dilation_automorphism :
    ∀ {n : ℕ} (a : Fin n → ℕ) (_ha : Monotone a)
    (u : ℝ) (_hu : u ≠ 0),
    (∀ A : Matrix (Fin n) (Fin n) ℝ, UnitUpper A → UnitUpper (dilate a u A)) ∧
    (∀ A B : Matrix (Fin n) (Fin n) ℝ, UnitUpper A → UnitUpper B →
       dilate a u (A * B) = dilate a u A * dilate a u B) ∧
    (∀ A, dilate a u⁻¹ (dilate a u A) = A) ∧
    ∀ A, dilate a u (dilate a u⁻¹ A) = A :=
  by sorry

/-- Lemma 3.1. -/
theorem polynomial_inverse_closed :
    ∀ {n : ℕ} (a : Fin n → ℕ) (_ha : Monotone a)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (_hA : UnitUpper A) (_hdA : DegreeBound a A),
    ∃ C : Matrix (Fin n) (Fin n) ℝ[X],
      UnitUpper C ∧ DegreeBound a C ∧ A * C = 1 ∧ C * A = 1 :=
  by sorry

/-- Lemma 3.2. -/
theorem polynomial_rounding :
    ∀ {n : ℕ} (a : Fin n → ℕ) (_ha : Monotone a)
    (A : Matrix (Fin n) (Fin n) ℝ[X])
    (_hA : UnitUpper A) (_hdA : DegreeBound a A)
    (M : ℕ) (Λ R : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (_hunit : ∀ t < M, UnitUpper (Λ (t : ℝ)))
    (_hint : ∀ t < M, IntegralMatrix (Λ (t : ℝ)))
    (_hprod : ∀ t < M, evalMat A (t : ℝ) * Λ (t : ℝ) = R (t : ℝ))
    (lo : Matrix (Fin n) (Fin n) ℝ) (ξ : ℝ)
    (_hM : ∀ i j, i < j → a j - a i < M)
    (_hbox : ∀ i j, i < j → ∀ t < M,
      R (t : ℝ) i j ∈ Set.Icc (lo i j) (lo i j + ξ))
    (_hsmall : ∀ i j, i < j → (2 : ℝ) ^ (a j - a i + 1) * ξ < 1),
    ∃ C Q : Matrix (Fin n) (Fin n) ℝ[X],
      UnitUpper C ∧ UnitUpper Q ∧ DegreeBound a C ∧ DegreeBound a Q ∧
      IntegerValued C ∧ A * C = Q ∧
      (∀ t < M, evalMat C (t : ℝ) = Λ (t : ℝ)) ∧
      (∀ t < M, evalMat Q (t : ℝ) = R (t : ℝ)) ∧
      ∀ i j, IsIntegralReal (((a j - a i).factorial : ℝ) *
        (C i j).coeff (a j - a i)) :=
  by sorry

/-- Lemma 3.3. -/
theorem exists_minimizer :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (_hA : UnitUpper A),
    ∃ C : Lattice n, size A = energy (A * C.val) :=
  by sorry

/-- Lemma 3.3. -/
theorem continuous_size :
    ∀ {n : ℕ}, Continuous (fun A : Unitriangular n => size A.val) :=
  by sorry

/-- Lemma 3.3. -/
theorem size_mul_lattice :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Lattice n),
    size (A * B.val) = size A :=
  by sorry

/-- Lemma 3.3. -/
theorem size_le_strictUpper_dimension_bound :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (_hA : UnitUpper A),
    size A ≤ (Fintype.card {ij : Fin n × Fin n // ij.1 < ij.2} : ℝ) / 4 :=
  by sorry

/-- Lemma 3.3. -/
theorem finite_all_minimizers_on_compact :
    ∀ {n : ℕ}
    (K : Set (Matrix (Fin n) (Fin n) ℝ))
    (_hK : IsCompact K) (_hunit : ∀ A ∈ K, UnitUpper A),
    Set.Finite {C : Lattice n | ∃ A ∈ K, size A = energy (A * C.val)} :=
  by sorry

/-- Lemma 3.4. -/
theorem polynomial_size_varies_on_interval :
    ∀ {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ[X]) (_hQ : UnitUpper Q)
    (u v : ℝ) (_huv : evalMat Q u ≠ evalMat Q v)
    (a b : ℝ) (_hab : a < b),
    ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b,
      size (evalMat Q s) ≠ size (evalMat Q t) :=
  by sorry

/-- Lemma 3.5, uniform sampling. -/
theorem compact_family_uniform_all_color_sampling :
    ∀ {X : Type*} [PseudoMetricSpace X]
    (K : Set X) (_hK : IsCompact K) (f : X → ℝ → ℝ)
    (_hcont : ContinuousOn (fun z : X × ℝ => f z.1 z.2)
      (K ×ˢ Set.Icc (0 : ℝ) 1))
    (r : ℕ) (_hr : 1 ≤ r) (h : ℝ) (_hh : 0 < h)
    (_hvar : ∀ x ∈ K, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      20 * r * h ≤ |f x u - f x v|),
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ x ∈ K, ∀ T : ℝ, T₀ ≤ T →
      ∀ c : ℕ, c < r → ∃ j : ℕ, j ≤ Nat.floor T ∧
        Int.floor (f x ((j : ℝ) / T) / h) % (r : ℤ) = (c : ℤ) :=
  by sorry

/-- Lemma 3.6. -/
theorem exists_samples_force_initial_flatness :
    ∀ (D : ℕ) (T ρ : ℝ) (_hρ : 0 < ρ),
    ∃ M : ℕ, D + 2 ≤ M ∧ ∀ p : Polynomial ℝ, p.natDegree ≤ D →
      (∀ n : ℕ, n < M → |p.eval (n : ℝ)| ≤ 1 / 2) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, |p.eval t - p.eval 0| < ρ :=
  by sorry

/-- Lemma 3.6. -/
theorem abs_coeff_le_of_bounded_interval :
    ∀ (p : Polynomial ℝ) (w : ℕ) (_hdeg : p.natDegree ≤ w) (_hw : 0 < w)
    (J B : ℝ) (_hJ : 0 < J)
    (_hbound : ∀ t ∈ Set.Icc (0 : ℝ) J, |p.eval t| ≤ B),
    |p.coeff w| ≤ ((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) *
      B / J ^ w :=
  by sorry

/-- Proposition 3.7. -/
theorem sharp_uniform_matrix_approximation :
    ∀ {n : ℕ} (D r : ℕ) (_hr : 1 ≤ r),
    ∃ L : ℕ, 0 < L ∧ ∃ h > (0 : ℝ), ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ a : Fin n → ℕ, StrictMono a → (∀ i j, i < j → a j - a i ≤ D) →
      ∀ A : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper A → DegreeBound a A →
      ∀ k : ℕ, k₀ ≤ k → ∀ c : ℕ, c < r →
      (∀ j : ℕ, j < k → Int.floor (size (evalMat A j) / h) % (r : ℤ) ≠ c) →
      ∃ γ E : Matrix (Fin n) (Fin n) ℝ,
        UnitUpper γ ∧ IntegralMatrix γ ∧ UnitUpper E ∧
        dilate a (L : ℝ) (extract a A) * γ = E ∧
        ∀ i j, i < j → |E i j| ≤
          (((2 : ℝ) ^ (a j - a i) * ((a j - a i : ℕ) : ℝ) ^ (a j - a i) /
            ((a j - a i).factorial : ℝ)) * (3 / 4)) *
              (2 * L) ^ (a j - a i) / (k : ℝ) ^ (a j - a i) :=
  by sorry

/-- Proposition 3.7, exact dilation (3.23). -/
theorem proposition_3_7 :
    ∀ {n : ℕ} (D r : ℕ) (_hr : 1 ≤ r),
    ∃ W : ℕ, 0 < W ∧ ∃ h > (0 : ℝ),
      ∀ a : Fin n → ℕ, StrictMono a → (∀ i j, i < j → a j - a i ≤ D) →
      ∀ A : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper A → DegreeBound a A →
      ∀ k : ℕ, 4 * W + 2 ≤ k → ∀ c : ℕ, c < r →
      (∀ j : ℕ, j < k → Int.floor (size (evalMat A j) / h) % (r : ℤ) ≠ c) →
      ∃ γ E : Matrix (Fin n) (Fin n) ℝ,
        UnitUpper γ ∧ IntegralMatrix γ ∧ UnitUpper E ∧
        dilate a (dilation D W : ℝ) (extract a A) * γ = E ∧
        ∀ i j, i < j → |E i j| ≤
          (((2 : ℝ) ^ (a j - a i) * ((a j - a i : ℕ) : ℝ) ^ (a j - a i) /
            ((a j - a i).factorial : ℝ)) * (3 / 4)) *
              (2 * (dilation D W : ℝ)) ^ (a j - a i) / (k : ℝ) ^ (a j - a i) :=
  by sorry

/-- Lemma 3.8. -/
theorem matrix_last_column_decoding :
    ∀ {n : ℕ} (x : Fin (n + 1) → ℝ)
    (γ : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ)
    (E : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (_hdiag : γ (Fin.last (n + 1)) (Fin.last (n + 1)) = 1)
    (_hprod : band x * realMatrix γ = E)
    (_hcenter : ∀ i : Fin (n + 1),
      -(1 / 2 : ℝ) ≤ E i.castSucc (Fin.last (n + 1)) ∧
        E i.castSucc (Fin.last (n + 1)) < 1 / 2),
    LastColumn.nested (List.ofFn x) + (γ 0 (Fin.last (n + 1)) : ℝ) =
        E 0 (Fin.last (n + 1)) ∧
      integerDistance (LastColumn.nested (List.ofFn x)) =
        |E 0 (Fin.last (n + 1))| :=
  by sorry

/-- Example 3.9. -/
theorem explicit_product :
    ∀ (x y z : ℝ),
    input x y z * realMatrix (correction x y z) = residual x y z :=
  by sorry

/-- Example 3.9. -/
theorem residual_centered :
    ∀ (x y z : ℝ),
    InUnitBox (fun _ _ => -(1 / 2 : ℝ)) (residual x y z) :=
  by sorry

/-- Example 3.9. -/
theorem explicit_canonical_unique :
    ∀ (x y z : ℝ)
    (C : Matrix (Fin 4) (Fin 4) ℝ) (_hC : UnitUpper C) (_hiC : IntegralMatrix C)
    (_hbox : InUnitBox (fun _ _ => -(1 / 2 : ℝ)) (input x y z * C)),
    C = realMatrix (correction x y z) ∧ input x y z * C = residual x y z :=
  by sorry

/-- Example 3.9. -/
theorem specialGP_example :
    ∀ (α β γ : ℝ) (u v w : ℕ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (t : ℝ),
    let P := SpecialGP.nest α u hu (SpecialGP.nest β v hv (SpecialGP.atom γ w hw))
    input (α * t ^ u) (β * t ^ v) (γ * t ^ w) *
        realMatrix (correction (α * t ^ u) (β * t ^ v) (γ * t ^ w)) =
      residual (α * t ^ u) (β * t ^ v) (γ * t ^ w) ∧
    integerDistance (P.eval t) =
      |residual (α * t ^ u) (β * t ^ v) (γ * t ^ w) 0 3| :=
  by sorry

/-- Theorem 4.1 for systems with polynomial coordinates. -/
theorem returns_of_polynomial_coordinates :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X]
    {T : X → X} {x : X} (_h : HasPolynomialCoordinates T x),
    HasSpecialReturnNeighborhoods T x :=
  by sorry

/-- Theorem 4.3, bounded gaps in the recurrence argument. -/
theorem syndetic_multipleReturns :
    ∀ {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (_hmin : ForwardMinimal T) (U : Set X) (_ho : IsOpen U)
    (_hne : U.Nonempty) (ℓ : ℕ), Syndetic (multipleReturns T U ℓ) :=
  by sorry

/-- Theorem 4.3, finite pattern argument. -/
theorem exceptional_not_piecewise :
    ∀ {A B : Set ℕ} (_hBA : B ⊆ A)
    (_h : ∀ F : Finset ℕ, (↑F : Set ℕ) ⊆ A →
      Syndetic {t | ∀ f ∈ F, f + t ∈ B}), ¬ PiecewiseSyndetic (A \ B) :=
  by sorry

/-- Theorem 4.3 under linear lifting. -/
theorem exceptional_returns :
    ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [MetrizableSpace X] [MetrizableSpace Y]
    [Nonempty X] {T : X ≃ₜ X} {R : Y ≃ₜ Y} {π : X → Y} (_hm : ForwardMinimal T) (_h : FactorMap T R π)
    (_hl : LinearLifting T π) (U : Set X) (_ho : IsOpen U) (ℓ : ℕ),
    ¬ PiecewiseSyndetic (multipleReturns R (interior (π '' U)) ℓ \ multipleReturns T U ℓ) :=
  by sorry

/-- Proposition 4.4. -/
theorem rLarge_iff_clopenRecurrence :
    ∀ (S : Set ℕ) (r : ℕ),
    RLarge S r ↔ ClopenRecurrence S r :=
  by sorry

/-- Corollary 4.5, binary obstruction. -/
theorem not_twoLarge :
    ∀ {α : ℕ → ℝ} (_hα : Summable α), ¬ TwoLarge (PhaseSet α) :=
  by sorry

/-- Corollary 4.5, three-color obstruction. -/
theorem not_three_large_union :
    ∀ {E : Set ℕ} (_h : ¬ TwoLarge E),
    ¬ RLarge (offThree ∪ E) 3 :=
  by sorry

/-- Corollary 4.5, three-color obstruction. -/
theorem split_offThree :
    ∀ (E : Set ℕ) (_hE : ¬ TwoLarge E),
    Disjoint offThree (E \ offThree) ∧ offThree ∪ (E \ offThree) = offThree ∪ E ∧
    ¬ TwoLarge offThree ∧ ¬ TwoLarge (E \ offThree) :=
  by sorry

/-- Remark 4.6, odd-difference obstruction. -/
theorem not_three_large_union_odd :
    ∀ {E : Set ℕ} (_h : ¬ TwoLarge E),
    ¬ RLarge (offTwo ∪ E) 3 :=
  by sorry

/-- Corollary 4.5, Alweiss existence theorem. -/
theorem recurrent_obstruction :
    ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E :=
  by sorry

/-- Corollary 4.5, Alweiss existence theorem. -/
theorem phase_witness :
    ∃ α : ℕ → ℝ, Summable α ∧ NilBohrRecurrent (Alweiss.PhaseSet α) ∧
      ∃ c : ℕ → Fin 2, ∀ d ∈ Alweiss.PhaseSet α, ∀ a : ℕ,
        ¬ ∀ j : ℕ, j < 200 → c (a + j*d) = c a :=
  by sorry

/-- Corollary 4.5, unconditional syndetic obstruction. -/
theorem syndetic_obstruction :
    ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E ∧
      Syndetic (offThree ∪ E) ∧ NilBohrRecurrent (offThree ∪ E) ∧
      ¬ RLarge (offThree ∪ E) 3 ∧ ¬ VanDerWaerdenLarge (offThree ∪ E) ∧
      Disjoint offThree (E \ offThree) ∧ offThree ∪ (E \ offThree) = offThree ∪ E ∧
      ¬ TwoLarge offThree ∧ ¬ TwoLarge (E \ offThree) ∧
      Syndetic (offTwo ∪ E) ∧ NilBohrRecurrent (offTwo ∪ E) ∧ ¬ RLarge (offTwo ∪ E) 3 :=
  by sorry

/-- Lemma 5.1. -/
theorem constant_bootstrap : ArbitrarilySmallPolychromaticApproximation :=
  by sorry

/-- Theorem 1.7(ii). -/
theorem theorem_1_7_ii :
    ∀ {S : Set ℕ} (_hs : PiecewiseSyndetic S),
    TwoLarge S ↔ NilBohrRecurrent S :=
  by sorry

/-- Theorem 4.1. -/
theorem theorem_4_1 :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    (T : X ≃ₜ X) (_hT : IsNil X T) (_hm : ForwardMinimal T)
    (x : X) (U : Set X) (_ho : IsOpen U) (_hx : x ∈ U),
    ∃ m : ℕ, 0 < m ∧ ∃ P : Fin m → SpecialGP, ∃ ε : ℝ,
      0 < ε ∧ specialNeighborhood P ε ⊆ returnTimes T x U :=
  by sorry

/-- Proposition 4.2. -/
theorem proposition_4_2 :
    ∀ (S : Set ℕ),
    (NilBohrRecurrent S ↔ Pointwise (IsPro IsNil) S) ∧
    (Pointwise (IsPro IsNil) S ↔ Multiple (IsPro IsNil) S) :=
  by sorry

/-- Theorem 4.3. -/
theorem theorem_4_3 :
    ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [MetrizableSpace X] [MetrizableSpace Y]
    [Nonempty X] (T : X ≃ₜ X) (R : Y ≃ₜ Y) (π : X → Y)
    (_hm : ForwardMinimal T) (_h : HKM.UniversalFactor IsNil T R π)
    (U : Set X) (_ho : IsOpen U) (ℓ : ℕ),
    ¬ PiecewiseSyndetic (multipleReturns R (interior (π '' U)) ℓ \ multipleReturns T U ℓ) :=
  by sorry

/-- Corollary 4.5. -/
theorem corollary_4_5 :
    ∃ S : Set ℕ, TwoLarge S ∧ ¬ RLarge S 3 :=
  by sorry

/-- Partition consequence. -/
theorem partition_failure :
    ∃ A B : Set ℕ, Disjoint A B ∧ TwoLarge (A ∪ B) ∧ ¬ TwoLarge A ∧ ¬ TwoLarge B :=
  by sorry

/-- Corollary 4.5, full witness. -/
theorem separation :
    ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E ∧
      TwoLarge (offThree ∪ E) ∧ ¬ RLarge (offThree ∪ E) 3 ∧
      ¬ VanDerWaerdenLarge (offThree ∪ E) ∧
      Disjoint offThree (E \ offThree) ∧ offThree ∪ (E \ offThree) = offThree ∪ E ∧
      ¬ TwoLarge offThree ∧ ¬ TwoLarge (E \ offThree) ∧
      TwoLarge (offTwo ∪ E) ∧ ¬ RLarge (offTwo ∪ E) 3 :=
  by sorry

/-- Remark 4.6. -/
theorem remark_4_6 :
    ∀ {E : Set ℕ} (_hr : NilBohrRecurrent E) (_he : ¬ TwoLarge E),
    TwoLarge (offTwo ∪ E) ∧ ¬ RLarge (offTwo ∪ E) 3 :=
  by sorry

/-- Application after Theorem 4.1. -/
theorem return_obstruction :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    (T : X ≃ₜ X) (_hT : IsNil X T) (_hm : ForwardMinimal T)
    (x : X) (U : Set X) (_hx : x ∉ closure U),
    ¬ TwoLarge (returnTimes T x U) :=
  by sorry

/-- Finite-order structure implication. -/
theorem finite_order : FiniteOrderInput IsNil :=
  by sorry

/-- Theorem 4.3, maximal factor existence. -/
theorem maximal : HasMaximalFactors IsNil :=
  by sorry

/-- Section 4, single inverse limit. -/
theorem arithmetic_iff_pro :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X] {T : X ≃ₜ X} (_hm : ForwardMinimal T),
    ArithmeticSystem X T ↔ IsPro IsNil X T :=
  by sorry

/-- Section 4, single inverse limit. -/
theorem flatten :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X] {T : X ≃ₜ X} (_hm : ForwardMinimal T),
    IsPro (IsPro IsNil) X T ↔ IsPro IsNil X T :=
  by sorry

/-- Section 4, universal factor property. -/
theorem universal_iff :
    ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [TopologicalSpace Y] [MetrizableSpace Y] {T : X ≃ₜ X} {R : Y ≃ₜ Y} {π : X → Y} [Nonempty X] (_hm : ForwardMinimal T),
    UniversalFactor IsNil T R π ↔ MaximalProFactor IsNil T R π :=
  by sorry

/-- Section 4, minimality criterion. -/
theorem minimal_iff_dense_orbit :
    ∀ {X : Type} [TopologicalSpace X] {T : X ≃ₜ X} [RegularSpace X] [Nonempty X] (_hT : IsNil X T),
    ForwardMinimal T ↔ ∃ x : X, Dense {y | ∃ n : ℕ, 0 < n ∧ T^[n] x = y} :=
  by sorry

/-- Proposition 4.2, finite stages. -/
theorem nilsystem_equivalence :
    ∀ (S : Set ℕ),
    (NilBohrRecurrent S ↔ Pointwise IsNil S) ∧
    (Pointwise IsNil S ↔ Multiple IsNil S) :=
  by sorry

/-- Theorem 1.7(ii), maximal factor proof. -/
theorem piecewise_via_maximal :
    ∀ {S : Set ℕ} (_hs : PiecewiseSyndetic S)
    (_hr : NilBohrRecurrent S), TwoLarge S :=
  by sorry

/-- Section 6, finite partition argument. -/
theorem large_partition_regular :
    ∀ {S : Set ℕ} (_hS : VanDerWaerdenLarge S)
    {ι : Type} [Fintype ι] (A : ι → Set ℕ) (_hcover : S ⊆ ⋃ i, A i),
    ∃ i, VanDerWaerdenLarge (A i) :=
  by sorry

/-- Section 6, finite partition argument. -/
theorem two_large_cell :
    ∀ {S : Set ℕ} (_hS : VanDerWaerdenLarge S)
    {ι : Type} [Fintype ι] (A : ι → Set ℕ) (_hcover : S ⊆ ⋃ i, A i),
    ∃ i, TwoLarge (A i) :=
  by sorry

/-- Remark 1.10. -/
theorem polychromatic :
    ∀ {X : Type*} {r : ℕ} (edges : Set (Set X)) (c : X → Fin r)
    (_hit : ∀ E ∈ edges, ∀ i, ∃ x ∈ E, c x = i),
    (∀ i, ∀ E ∈ edges, (E ∩ {x | c x = i}).Nonempty ∧ ¬ E ⊆ {x | c x ≠ i}) ∧
    (∀ b : Fin r → Fin 2, Function.Surjective b →
      ∀ E ∈ edges, ∃ x ∈ E, ∃ y ∈ E, b (c x) ≠ b (c y)) :=
  by sorry

/-- Remark 1.10. -/
theorem delete_smallest :
    ∀ {X : Type*} {r : ℕ} (_hr : 0 < r) (A : Finset X)
    (edges : Set (Set X)) (c : X → Fin r)
    (_hit : ∀ E ∈ edges, ∀ i, ∃ x ∈ E, c x = i),
    ∃ e : Fin r, (∀ i, (A.filter fun x => c x = e).card ≤ (A.filter fun x => c x = i).card) ∧
      (∀ E ∈ edges, ¬ E ⊆ (↑(A.filter fun x => c x ≠ e) : Set X)) ∧
      (1 - 1 / (r : ℝ)) * A.card ≤ ((A.filter fun x => c x ≠ e).card : ℝ) :=
  by sorry

/-- After Definition 1.3. -/
theorem no_pairs :
    ∀ {S : Set ℕ} (_hS : ¬ BohrRecurrent S),
    ∃ r : ℕ, 0 < r ∧ ∃ c : ℕ → Fin r,
      ∀ a d : ℕ, 0 < d → d ∈ S → c (a + d) ≠ c a :=
  by sorry

open MatrixProduct in
/-- Lemma 3.1, finite product. -/
theorem product_mul_mem :
    ∀ {m : ℕ} {n : Fin m → ℕ} {a : Weights n} (_ha : ∀ s, Monotone (a s))
    {A B : Curves n} (_hA : A ∈ H a) (_hB : B ∈ H a), A * B ∈ H a :=
  by sorry

open MatrixProduct in
/-- Lemma 3.1, finite product. -/
theorem product_inverse_mem :
    ∀ {m : ℕ} {n : Fin m → ℕ} {a : Weights n} (_ha : ∀ s, Monotone (a s))
    {A : Curves n} (_hA : A ∈ H a), ∃ B ∈ H a, A * B = 1 ∧ B * A = 1 :=
  by sorry

open MatrixProduct in
/-- Lemma 3.1, finite product. -/
theorem product_reparam_mem :
    ∀ {m : ℕ} {n : Fin m → ℕ} {a : Weights n} {A : Curves n} (_hA : A ∈ H a) (b q : ℝ),
    reparam A b q ∈ H a :=
  by sorry

open MatrixProduct in
/-- Lemma 3.2, finite product. -/
theorem product_rounding_of_common_box :
    ∀ {m : ℕ} {n : Fin m → ℕ} (a : Weights n) (_ha : ∀ s, Monotone (a s)) (D M : ℕ)
    (_hD : ∀ s i j, i < j → a s j - a s i ≤ D) (_hM : D + 2 ≤ M)
    (A : Curves n) (hA : ∀ s, UnitUpper (A s)) (_hdA : ∀ s, DegreeBound (a s) (A s))
    (lo : Coordinate n → ℝ) (ξ : ℝ) (_hξ : 0 ≤ ξ)
    (_hsmall : (2 : ℝ) ^ (D + 1) * ξ < 1)
    (_hbox : ∀ s i j (hij : i < j), ∀ t : ℕ, t < M →
      PaperMatrix.rep (A s) (hA s) t i j ∈
        Set.Icc (lo ⟨s,⟨(i,j),hij⟩⟩) (lo ⟨s,⟨(i,j),hij⟩⟩ + ξ)),
    ∃ C Q : Curves n,
      (∀ s, UnitUpper (C s)) ∧ (∀ s, UnitUpper (Q s)) ∧
      (∀ s, DegreeBound (a s) (C s)) ∧ (∀ s, DegreeBound (a s) (Q s)) ∧
      (∀ s, IntegerValued (C s)) ∧ (∀ s, A s * C s = Q s) ∧
      (∀ s, ∀ t : ℕ, t < M → evalMat (Q s) t = PaperMatrix.rep (A s) (hA s) t) ∧
      ∀ s i j, IsIntegralReal (((a s j - a s i).factorial : ℝ) *
        (C s i j).coeff (a s j - a s i)) :=
  by sorry

open MatrixProduct in
/-- Lemma 3.3, finite product. -/
theorem product_isLeast_energy :
    ∀ {m : ℕ} {n : Fin m → ℕ} (A : G n),
    IsLeast (Set.range fun C : Γ n => MatrixProduct.energy (translate A C)) (MatrixProduct.size A) :=
  by sorry

open MatrixProduct in
/-- Lemma 3.3, finite product. -/
theorem product_continuous_size :
    ∀ {m : ℕ} (n : Fin m → ℕ), Continuous (MatrixProduct.size (n := n)) :=
  by sorry

open MatrixProduct in
/-- Lemma 3.3, finite product. -/
theorem product_size_bounds :
    ∀ {m : ℕ} {n : Fin m → ℕ} (A : G n), 0 ≤ MatrixProduct.size A ∧ MatrixProduct.size A ≤ (ν n : ℝ) / 4 :=
  by sorry

open MatrixProduct in
/-- Lemma 3.3, finite product. -/
theorem product_size_translate :
    ∀ {m : ℕ} {n : Fin m → ℕ} (A : G n) (C : Γ n), MatrixProduct.size (translate A C) = MatrixProduct.size A :=
  by sorry

open MatrixProduct in
/-- Lemma 3.3, finite product. -/
theorem product_finite_minimizers :
    ∀ {m : ℕ} {n : Fin m → ℕ} (K : Set (G n)) (_hK : IsCompact K),
    Set.Finite {C : Γ n | ∃ A ∈ K, MatrixProduct.size A = MatrixProduct.energy (translate A C)} :=
  by sorry

open MatrixProduct in
/-- Lemma 3.4, finite product. -/
theorem product_size_varies :
    ∀ {m : ℕ} {n : Fin m → ℕ} (Q : Curves n) (hQ : ∀ s, UnitUpper (Q s))
    {u v : ℝ} (_huv : curve Q hQ u ≠ curve Q hQ v) {a b : ℝ} (_hab : a < b),
    ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, MatrixProduct.size (curve Q hQ s) ≠ MatrixProduct.size (curve Q hQ t) :=
  by sorry

open MatrixProduct in
/-- Lemma 3.5, finite product. -/
theorem product_uniform_sampling :
    ∀ {m : ℕ} (n : Fin m → ℕ) (D r : ℕ) (_hr : 1 ≤ r),
    ∃ h > (0 : ℝ), ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ Q : Curves n, ∀ hQ : ∀ s, UnitUpper (Q s),
      Degrees Q D →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖entries (curve Q hQ t)‖ ≤ 1) →
      ‖entries (curve Q hQ 1) - entries (curve Q hQ 0)‖ = 1 / 4 →
      ∀ T : ℝ, T₀ ≤ T → ∀ c : ℕ, c < r →
        ∃ j : ℕ, j ≤ Nat.floor T ∧
          Int.floor (MatrixProduct.size (curve Q hQ ((j : ℝ) / T)) / h) % (r : ℤ) = c :=
  by sorry

open MatrixProduct in
/-- Lemma 3.5, finite product. -/
theorem product_coefficient_bound :
    ∀ {m : ℕ} (n : Fin m → ℕ) (D r : ℕ) (_hr : 1 ≤ r),
    ∃ h > (0 : ℝ), ∃ M : ℕ, D + 2 ≤ M ∧
      ∀ Q : Curves n, ∀ hQ : ∀ s, UnitUpper (Q s), Degrees Q D → ∀ J : ℝ, 0 < J →
        (∀ k : ℕ, k < M → ∀ s i j, i < j → |evalMat (Q s) k i j| ≤ 1 / 2) →
        ∀ c : ℕ, c < r →
          (∀ j : ℕ, j ≤ Nat.floor J →
            Int.floor (MatrixProduct.size (curve Q hQ j) / h) % (r : ℤ) ≠ c) →
          ∀ s i j, i < j → ∀ w : ℕ, 0 < w → (Q s i j).natDegree ≤ w →
            |(Q s i j).coeff w| ≤
              ((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) * (3 / 4) / J ^ w :=
  by sorry

open MatrixProduct in
/-- Proposition 3.7, finite product. -/
theorem product_proposition_3_7 :
    ∀ {m : ℕ} (n : Fin m → ℕ) (D r : ℕ) (_hr : 1 ≤ r),
    ∃ W : ℕ, 0 < W ∧ 0 < dilation D W ∧ ∃ h > (0 : ℝ),
      ∀ a : Weights n, (∀ s, StrictMono (a s)) → (∀ s i j, i < j → a s j - a s i ≤ D) →
      ∀ A : Curves n, ∀ hA : ∀ s, UnitUpper (A s), (∀ s, DegreeBound (a s) (A s)) →
      ∀ k : ℕ, 4 * W + 2 ≤ k → ∀ c : ℕ, c < r →
      (∀ j : ℕ, j < k → Int.floor (MatrixProduct.size (curve A hA j) / h) % (r : ℤ) ≠ c) →
      ∃ γ : Γ n, ∃ E : G n,
        (∀ s, dilate (a s) (dilation D W : ℝ) (extract (a s) (A s)) * (γ s).val =
          (E s).val) ∧
        ∀ s i j, i < j → let w := a s j - a s i; |(E s).val i j| ≤
            (((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) * (3 / 4)) *
              (2 * (dilation D W : ℝ)) ^ w / (k : ℝ) ^ w :=
  by sorry

end Submission
end NilBohr
