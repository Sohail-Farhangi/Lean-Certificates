module

public import NilBohr.Construction
public import NilBohr.PolyFiniteOrder
public import NilBohr.MetricPairs
public import NilBohr.ProductAlgebra
public import NilBohr.ProductSharp

/-! # The remaining implications of Section 4

All geometric inputs are ordinary arguments. In this route the
finite-order structure theorem is used only in the direction from
single-vertex rigidity to an inverse limit. This suffices for the reverse
implications of Proposition 4.2 as well as for Theorem 4.3.
-/

@[expose] public section
namespace NilBohr.Paper

open TopologicalSpace ProLimits NilSystems TopologicalReturnTimes

/-- Theorem 4.1 under the geometric orbit-coordinate hypothesis. -/
theorem theorem_4_1 (coord : CoordinateInput)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    (T : X ≃ₜ X) (hT : IsNil X T) (hm : ForwardMinimal T)
    (x : X) (U : Set X) (ho : IsOpen U) (hx : x ∈ U) :
    ∃ m : ℕ, 0 < m ∧ ∃ P : Fin m → SpecialGP, ∃ ε : ℝ,
      0 < ε ∧ specialNeighborhood P ε ⊆ returnTimes T x U :=
  V4.theorem41 coord X T hT hm x U ho hx

/-- Proposition 4.2 for countable towers of Lie nilsystems. -/
theorem proposition_4_2 (coord : CoordinateInput) (order : FiniteOrderInput IsNil)
    (S : Set ℕ) :
    (NilBohrRecurrent S ↔ Pointwise (IsPro IsNil) S) ∧
    (Pointwise (IsPro IsNil) S ↔ Multiple (IsPro IsNil) S) :=
  PolyFiniteOrder.proposition42 (V4.theorem41 coord) order S

/-- Theorem 4.3 uses only the finite-order structure implication. -/
theorem theorem_4_3 (order : FiniteOrderInput IsNil)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [MetrizableSpace X] [MetrizableSpace Y]
    [Nonempty X] (T : X ≃ₜ X) (R : Y ≃ₜ Y) (π : X → Y)
    (hm : ForwardMinimal T) (h : MaximalProFactor IsNil T R π)
    (U : Set X) (ho : IsOpen U) (ℓ : ℕ) :
    ¬ PiecewiseSyndetic (multipleReturns R (interior (π '' U)) ℓ \ multipleReturns T U ℓ) :=
  V4.theorem43 order.structureInput T R π hm h U ho ℓ

/-- A direct topological route to the disproof. It suffices that
minimal systems of finite order have presentations by arithmetic systems. -/
theorem arithmetic_criterion (order : FiniteOrderInput ArithmeticSystem) :
    CubeSeparation ArithmeticSystem := by
  intro X _ _ _ _ T hm x y he
  exact ((order.structureInput X T hm x y he).facePair hm).finiteSumsTo hm

/-- Theorem 1.7(ii). Combining with (i) gives an equivalence. -/
theorem theorem_1_7_ii (coord : CoordinateInput) (order : FiniteOrderInput IsNil)
    {S : Set ℕ} (hs : PiecewiseSyndetic S) :
    TwoLarge S ↔ NilBohrRecurrent S :=
  ⟨Theorems.twoLarge_nilBohrRecurrent, V4.theorem17ii coord order.structureInput hs⟩

/-- Corollary 4.5, with the two structural premises displayed. -/
theorem corollary_4_5 (coord : CoordinateInput) (order : FiniteOrderInput IsNil) :
    ∃ S : Set ℕ, TwoLarge S ∧ ¬ RLarge S 3 :=
  V4.corollary45 coord order.structureInput

theorem partition_failure (coord : CoordinateInput) (order : FiniteOrderInput IsNil) :
    ∃ A B : Set ℕ, Disjoint A B ∧ TwoLarge (A ∪ B) ∧ ¬ TwoLarge A ∧ ¬ TwoLarge B :=
  V4.not_partition_regular coord order.structureInput

end NilBohr.Paper
