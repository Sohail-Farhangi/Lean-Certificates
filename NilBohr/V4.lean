module

public import NilBohr.PairCriterion
public import NilBohr.AlweissRank
public import NilBohr.PolynomialModels
public import NilBohr.RegionalPairs
public import NilBohr.PaperMatrix

/-! # The dynamical conclusions of arXiv 2610.16605v4

The geometric assumptions in these reductions are explicit. The general
structure result used below says that points agreeing in every nilfactor
are regionally proximal of all orders. The passage from regional
proximality to finite sums does not require a further hypothesis.
-/

@[expose] public section
namespace NilBohr.V4

open ProLimits NilSystems Alweiss TopologicalSpace TestFactor

/-- Theorem 4.1 from polynomial coordinates. -/
theorem theorem41 (h : CoordinateInput) : Theorem41 IsNil :=
  theorem41_of_coordinates h

/-- Proposition 4.2 from two geometric hypotheses. -/
theorem proposition42 (coord : CoordinateInput) (shift : PolyGroup.MinimalShiftInput) (S : Set ℕ) :
    (NilBohrRecurrent S ↔ Pointwise (IsPro IsNil) S) ∧
    (Pointwise (IsPro IsNil) S ↔ Multiple (IsPro IsNil) S) :=
  PolyGroup.proposition_4_2_of_geometry coord shift S

/-- The separation implication of the structure theorem for higher
regional proximality. It is stated for ordinary, finite-step factors. -/
def StructureInput : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [Nonempty X] (T : X ≃ₜ X), ForwardMinimal T →
      ∀ x y, Same IsNil T x y → RegionallyProximalAllOrders T x y

/-- The structure implication suffices for the pair criterion. -/
theorem cubes_of_structure (h : StructureInput) : CubeSeparation IsNil := by
  intro X _ _ _ _ T hm x y he
  exact ((h X T hm x y he).facePair hm).finiteSumsTo hm

/-- Theorem 4.3 from the structure implication. -/
theorem theorem43 (hstr : StructureInput)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [MetrizableSpace X] [MetrizableSpace Y]
    [Nonempty X] (T : X ≃ₜ X) (R : Y ≃ₜ Y) (π : X → Y)
    (hm : ForwardMinimal T) (h : MaximalProFactor IsNil T R π)
    (U : Set X) (ho : IsOpen U) (ℓ : ℕ) :
    ¬ PiecewiseSyndetic (multipleReturns R (interior (π '' U)) ℓ \ multipleReturns T U ℓ) :=
  NilBohr.theorem43 (cubes_of_structure hstr).characteristic hm h U ho ℓ

/-- The joint arithmetic factor separates every pair separated by a nilfactor. -/
theorem arithmetic_cubes (coord : CoordinateInput) (cube : CubeSeparation IsNil) :
    CubeSeparation ArithmeticSystem := by
  intro X _ _ _ _ T hm x y hxy
  apply cube X T hm x y
  intro A
  have : Nonempty A.stage.X := ⟨A.p x⟩
  exact hxy {
    stage := A.stage
    belongs := theorem41 coord _ _ A.belongs (A.map.minimal hm)
    p := A.p
    map := A.map
  }

/-- Theorem 1.7(ii). -/
theorem theorem17ii (coord : CoordinateInput) (hstr : StructureInput)
    {S : Set ℕ} (hs : PiecewiseSyndetic S) (hr : NilBohrRecurrent S) :
    TwoLarge S :=
  piecewise_of_arithmetic_lifting (arithmetic_cubes coord (cubes_of_structure hstr)).lift hs hr

end NilBohr.V4
