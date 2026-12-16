module

public import NilBohr.Construction
public import NilBohr.HKMMaximal
public import NilBohr.HKMCoalescent
public import NilBohr.NilOrbit
public import NilBohr.NilReturn
public import NilBohr.PolyFiniteOrder
public import NilBohr.MetricPairs
public import NilBohr.ProductAlgebra
public import NilBohr.ProductSharp

/-! # The recurrence theorems in Section 4

Theorem 4.1 is proved by an induction on the lattice of a universal
cover. The finite-order inverse-limit implication is proved in HKMFinite.
-/

@[expose] public section
namespace NilBohr.Paper

open TopologicalSpace ProLimits NilSystems TopologicalReturnTimes

/-- Theorem 4.1 for all Lie nilsystems. -/
theorem theorem_4_1
    {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    (T : X ≃ₜ X) (hT : IsNil X T) (hm : ForwardMinimal T)
    (x : X) (U : Set X) (ho : IsOpen U) (hx : x ∈ U) :
    ∃ m : ℕ, 0 < m ∧ ∃ P : Fin m → SpecialGP, ∃ ε : ℝ,
      0 < ε ∧ specialNeighborhood P ε ⊆ returnTimes T x U :=
  Malcev.nil_return X T hT hm x U ho hx

/-- Proposition 4.2 for countable towers of Lie nilsystems. -/
theorem proposition_4_2
    (S : Set ℕ) :
    (NilBohrRecurrent S ↔ Pointwise (IsPro IsNil) S) ∧
    (Pointwise (IsPro IsNil) S ↔ Multiple (IsPro IsNil) S) :=
  PolyFiniteOrder.proposition42 Malcev.nil_return HKM.finite_order S

/-- The finite-stage equivalence used in the proof of Proposition 4.2. -/
theorem nilsystem_equivalence (S : Set ℕ) :
    (NilBohrRecurrent S ↔ Pointwise IsNil S) ∧
    (Pointwise IsNil S ↔ Multiple IsNil S) :=
  ⟨(proposition_4_2 S).1.trans pointwise_iff,
    pointwise_iff.symm.trans ((proposition_4_2 S).2.trans multiple_iff)⟩

/-- Theorem 4.3, using the universality formulation just before its statement. -/
theorem theorem_4_3
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [MetrizableSpace X] [MetrizableSpace Y]
    [Nonempty X] (T : X ≃ₜ X) (R : Y ≃ₜ Y) (π : X → Y)
    (hm : ForwardMinimal T) (h : HKM.UniversalFactor IsNil T R π)
    (U : Set X) (ho : IsOpen U) (ℓ : ℕ) :
    ¬ PiecewiseSyndetic (multipleReturns R (interior (π '' U)) ℓ \ multipleReturns T U ℓ) :=
  V4.theorem43 HKM.finite_order.structureInput T R π hm ((HKM.universal_iff hm).mp h) U ho ℓ

/-- A direct topological route to the disproof. It suffices that
minimal systems of finite order have presentations by arithmetic systems. -/
theorem arithmetic_criterion (order : FiniteOrderInput ArithmeticSystem) :
    CubeSeparation ArithmeticSystem := by
  intro X _ _ _ _ T hm x y he
  exact ((order.structureInput X T hm x y he).facePair hm).finiteSumsTo hm

theorem arithmetic_cubes : CubeSeparation ArithmeticSystem := by
  intro X _ _ _ _ T hm x y hxy
  apply V4.cubes_of_structure HKM.finite_order.structureInput X T hm x y
  intro A
  have : Nonempty A.stage.X := ⟨A.p x⟩
  exact hxy {
    stage := A.stage
    belongs := Malcev.nil_return _ _ A.belongs (A.map.minimal hm)
    p := A.p
    map := A.map
  }

/-- Direct proof using the maximal pro-nilfactor as in the paper. -/
theorem piecewise_via_maximal {S : Set ℕ} (hs : PiecewiseSyndetic S)
    (hr : NilBohrRecurrent S) : TwoLarge S :=
  twoLarge_of_piecewise Malcev.nil_return HKM.maximal
    (V4.cubes_of_structure HKM.finite_order.structureInput).characteristic hs hr

/-- Theorem 1.7(ii). Combining with (i) gives an equivalence. -/
theorem theorem_1_7_ii
    {S : Set ℕ} (hs : PiecewiseSyndetic S) :
    TwoLarge S ↔ NilBohrRecurrent S :=
  V4.piecewise_equivalence arithmetic_cubes hs

/-- Corollary 4.5. -/
theorem corollary_4_5 :
    ∃ S : Set ℕ, TwoLarge S ∧ ¬ RLarge S 3 :=
  V4.disproof arithmetic_cubes

theorem partition_failure :
    ∃ A B : Set ℕ, Disjoint A B ∧ TwoLarge (A ∪ B) ∧ ¬ TwoLarge A ∧ ¬ TwoLarge B :=
  V4.partition arithmetic_cubes

/-- The full witness, including its disjoint decomposition. -/
theorem separation :
    ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E ∧
      TwoLarge (offThree ∪ E) ∧ ¬ RLarge (offThree ∪ E) 3 ∧
      ¬ VanDerWaerdenLarge (offThree ∪ E) ∧
      Disjoint offThree (E \ offThree) ∧ offThree ∪ (E \ offThree) = offThree ∪ E ∧
      ¬ TwoLarge offThree ∧ ¬ TwoLarge (E \ offThree) ∧
      TwoLarge (offTwo ∪ E) ∧ ¬ RLarge (offTwo ∪ E) 3 :=
  V4.separation arithmetic_cubes

/-- Remark 4.6 holds for any recurrent set that fails binary largeness. -/
theorem remark_4_6 {E : Set ℕ} (hr : NilBohrRecurrent E) (he : ¬ TwoLarge E) :
    TwoLarge (offTwo ∪ E) ∧ ¬ RLarge (offTwo ∪ E) 3 :=
  ⟨(theorem_1_7_ii (offTwo_syndetic.piecewise.mono Set.subset_union_left)).mpr
    (hr.mono Set.subset_union_right), not_three_large_union_odd he⟩

/-- The application to Question 7.8 of Host, Kra and Maass. -/
theorem return_obstruction
    {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    (T : X ≃ₜ X) (hT : IsNil X T) (hm : ForwardMinimal T)
    (x : X) (U : Set X) (hx : x ∉ closure U) :
    ¬ TwoLarge (returnTimes T x U) :=
  not_twoLarge_returnTimes_of_not_mem_closure T x (theorem_4_1 T hT hm x) U hx

end NilBohr.Paper
