module

public import NilBohr.MaximalFactor
public import NilBohr.Separation
public import NilBohr.DiagonalSaturation
public import NilBohr.NilCoordinates
public import NilBohr.AlweissCompact

/-! # Two routes to the piecewise syndetic implication

One route uses finite-stage refinements and diagonal saturation. The other
asks for linear lifting on the joint image of all arithmetic factors.
-/

@[expose] public section
namespace NilBohr
open ProLimits NilSystems TopologicalSpace TopologicalReturnTimes TestFactor

/-- A system all of whose point returns contain arithmetic neighborhoods. -/
def ArithmeticSystem : SystemClass := fun _ _ T => ∀ x, HasSpecialReturnNeighborhoods T x

theorem arithmetic_system_returns : Theorem41 ArithmeticSystem :=
  by intro X _ _ _ _ T h _; exact h

theorem arithmetic_trivial_factor {X : Type} [TopologicalSpace X] [Nonempty X]
    (T : X ≃ₜ X) : Nonempty (TestFactor ArithmeticSystem T) := by
  refine ⟨{
    stage := { X := Unit, T := Homeomorph.refl Unit }
    p := fun _ => ()
    belongs := ?_
    map := ⟨continuous_const, fun u => ⟨Classical.ofNonempty, Subsingleton.elim _ u⟩,
      fun _ => rfl⟩
  }⟩
  intro x U _ hx
  refine ⟨1, one_pos, fun _ => .atom 0 1 one_pos, 1, one_pos, fun d hd => ⟨hd.1, ?_⟩⟩
  exact (Subsingleton.elim x _ : x = (Homeomorph.refl Unit)^[d] x) ▸ hx

/-- Qualitative lifting solely in terms of arithmetic factors. -/
def ArithmeticLifting : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [MetrizableSpace X] [MetrizableSpace Y]
    [Nonempty X] (T : X ≃ₜ X) (R : Y ≃ₜ Y) (π : X → Y), ForwardMinimal T →
    FactorMap T R π → (∀ x y, π x = π y ↔ Same ArithmeticSystem T x y) →
    LinearLifting T π

/-- The joint factor is constructed here. No general Lie theory is required
to deduce Theorem 1.7(ii) from this lifting hypothesis. -/
theorem piecewise_of_arithmetic_lifting (h : ArithmeticLifting)
    {S : Set ℕ} (hs : PiecewiseSyndetic S) (hr : NilBohrRecurrent S) : TwoLarge S := by
  apply (twoLarge_iff_clopenRecurrence S).mpr
  intro X _ _ _ _ T hm
  obtain ⟨D⟩ := arithmetic_trivial_factor T
  obtain ⟨A,hA⟩ := sequence D
  let : Nonempty (Image A) := ⟨project A (Classical.ofNonempty : X)⟩
  have hp := projectMap A
  have hl := h X _ T _ _ hm hp (fun x y =>
    ⟨fun he => hA x y (congrFun (congrArg Subtype.val he)),
      fun he => Subtype.ext (funext (fun i => he (A i)))⟩)
  exact two_cells hs hm hp hl (multiple_of_theorem41 arithmetic_system_returns hr
    _ _ (returns A hm arithmetic_system_returns) (hp.minimal hm))

def CommonRefinements (K : SystemClass) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
    [Nonempty Y] (R : Y ≃ₜ Y), ForwardMinimal R →
    Nonempty (TestFactor K R) ∧
    ∀ A B : TestFactor K R, ∃ C, Refines C A ∧ Refines C B

theorem Theorems.corollary45_of_diagrams
    (coord : CoordinateInput) (join : CommonRefinements IsNil)
    (sat : HasSaturatedDiagrams IsNil) (hit : Alweiss.PointwiseInput) :
    ∃ S : Set ℕ, TwoLarge S ∧ ¬ RLarge S 3 :=
  Theorems.corollary45 (theorem41_of_coordinates coord) (maximal_of_refinements join)
    sat.characteristic (Alweiss.fromPrefix (Alweiss.fromPointwise hit))

theorem Theorems.corollary45_of_lifting
    (lift : ArithmeticLifting) (hit : Alweiss.PointwiseInput) :
    ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E ∧
      TwoLarge (offThree ∪ E) ∧ ¬ RLarge (offThree ∪ E) 3 ∧
      ¬ VanDerWaerdenLarge (offThree ∪ E) ∧
      Disjoint offThree (E \ offThree) ∧ offThree ∪ (E \ offThree) = offThree ∪ E ∧
      ¬ TwoLarge offThree ∧ ¬ TwoLarge (E \ offThree) := by
  obtain ⟨E,hr,he⟩ := Alweiss.seed (Alweiss.fromPrefix (Alweiss.fromPointwise hit))
  have ht := not_three_large_union he
  exact ⟨E,hr,he,piecewise_of_arithmetic_lifting lift
    (offThree_syndetic.piecewise.mono Set.subset_union_left)
    (hr.mono Set.subset_union_right), ht, fun h => ht (h 3 (by decide)), split_offThree E he⟩

end NilBohr
