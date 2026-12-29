module
public import Katznelson.NilGeometry
public import Katznelson.Statements
public import Katznelson.Tests
public import Katznelson.Exception
public import Katznelson.Slot
public import Revision.XNSame
public import Revision.XNAll
public import Revision.XI2Tower
public import Revision.JTransfer
public import Revision.Pointwise
public import Revision.XCTracks
public import Revision.XUWitness
public import Revision.AYCycles

/-! The exercise interface uses propositions, not placeholder proofs. -/
@[expose] public section
namespace Katznelson.Submission

def Sharp : Prop := ∃ R : Set ℕ, 0 ∉ R ∧ (∀ r ∈ R, 4 ∣ r) ∧ Bohr R ∧
    NilReturns R ∧ NilBohr.NilBohrRecurrent R ∧
    ChromaticNumber R 4 ∧ ∃ Y : Binary, Y.Strict ∧ Y.Four ∧ Y.Avoids R

def Minima : Prop := ∀ d : ℕ, 0 < d →
    LeastColors (fun S => BohrRank S d) 4 ∧ LeastColors (FiniteTest d) (min (d+1) 4)

def BoundaryProblem : Prop := ∀ P : Set Profile, P.Nonempty → IsClosed P →
  ∃ R : Set ℕ, 0 ∉ R ∧ Necessary R P ∧
    ∃ Y : Binary, Y.Avoids R ∧ Nonempty (P ≃ₜ Y.act.Boundary)

def Budget : Prop := ∀ (p K m d : ℕ) [Fact p.Prime], 2 ≤ K →
    3*(K*(p-1))/p ≤ d → d < m → ∀ a : ZMod p, a ≠ 0 →
    3*(K*(p-1))/p ≤ 3*K-1 ∧ ∀ c : Hamming.Word m p → Fin K,
      ∃ x y, x ≠ y ∧ Hamming.arc a d x y ∧ c x = c y

/-! The 29 December 2026 version. The order of quantifiers in these
propositions keeps each construction tied to a single set of times. -/

open MeasureTheory Set Filter Topology TopologicalSpace
open Drive Hull Lifting Paper Revised ZeroCase Lifting.Averaging Lifting.Averaging.Positive

def ArticleA : Prop :=
    ∃ (R : Set ℕ) (Y : Binary), 0 ∉ R ∧ (∀ r ∈ R, 4 ∣ r) ∧ Bohr R ∧
      NilReturns R ∧ NilBohr.NilBohrRecurrent R ∧ RankTwoWitness R ∧
      PolynomialReturns.FullNil R ∧ (∀ y : Y.states, Exceptional y.val) ∧
      Eight (Double.distances R) Y ∧
      IsClopen Y.one ∧ Strict (shift Y) ∧ FourOpen (shift Y) R Y.one ∧
      ChromaticNumber R 4 ∧ shared Y ∧
      ∀ x : Y.states, UniformWord x.val ∧ GapFour (Ones x.val) ∧
        ∀ r ∈ R, (r : ℤ) ∉ Diff (Ones x.val)

def ExactObstruction (n : ℕ) (D : Set ℕ) : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
    (_ : MeasurableSpace X) (_ : BorelSpace X)
    (T : X ≃ₜ X) (U : Set X) (μ : ProbabilityMeasure X)
    (he : (action T).ErgodicLaw μ),
    Strict T ∧ Distal (action T) ∧ ExactRank (n+1) (action T) ∧
      FourOpen T D U ∧ Ergodic T (μ:Measure X) ∧
      CompactHeight (n+1) (measured he.1) ∧ ¬ Mixture (FiniteRank n) (measured he.1)

def ArticleB : Prop := ∀ n : ℕ, 0 < n →
    ∃ D : Set ℕ, 0 ∉ D ∧
      (∀ Y, Mixture (FiniteRank n) Y → AdmissibleReturns D Y) ∧
      (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
        (T : System X), T.Minimal → RankLE n T → OpenReturns D T) ∧
      ExactObstruction n D

open Dynamics ZeroCase.Sections in
def CoveredObstruction (S : Set ℕ) := ∃ (X : Set Ω) (_ : IsClosed X) (_ : X.Nonempty)
    (F : X ≃ₜ X) (μ : ProbabilityMeasure X) (U : Set X),
    Strict F ∧ Rigid F ∧ WeakMix F (μ : Measure X) ∧
    Ergodic (Prod.map F F) ((μ : Measure X).prod (μ : Measure X)) ∧
    coverEntropy F Set.univ = 0 ∧ FourOpen F S U

def ArticleC : Prop :=
    ∃ S : Set ℕ, 0 ∉ S ∧
      (∀ Y, Mixture JoinedTower Y → AdmissibleReturns S Y) ∧
      (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
        (T : System X), T.Minimal → Distal T → OpenReturns S T) ∧
      LinearPointwise S ∧ JointPointwise S ∧
      (∀ F, Works S F ↔ JointRoot F) ∧ CoveredObstruction S

def ArticleD : Prop := ∀ P : Set Profile, P.Nonempty → IsClosed P →
    ∃ R : Set ℕ, 0 ∉ R ∧
      (∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z]
        [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z] (T : Z ≃ₜ Z),
        (∀ x, Dense (Set.range (fun n : ℤ => (T ^ n) x))) →
        (∃ U, IsOpen U ∧ Set.Nonempty U ∧ missed T R U) →
          Nonempty (P ↪ ergodics T)) ∧
      ∃ Y : Binary, (∀ x, Dense (Set.range (fun n : ℤ => (shift Y ^ n) x))) ∧
        Nonempty (P ≃ₜ ergodics (shift Y)) ∧ Y.one.Nonempty ∧ missed (shift Y) R Y.one ∧
          (⋃ i : Fin 11, (shift Y : Y.states → Y.states)^[i.val] ⁻¹' Y.one) = univ

end Katznelson.Submission
