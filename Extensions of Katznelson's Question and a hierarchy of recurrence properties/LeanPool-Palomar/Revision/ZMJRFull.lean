module
public import Revision.ZMJRBox

/-! The generating tests separate bounded functions on the entire path law. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
open Polynomial Degree Clock Joining
open Fibres
variable {Z : Process} {J : Law Z} {V : Times}
theorem zero_by_tests (x : PathB J) (hu : (B.state
    (J.ξ : Measure (Joining.Path Z))).m x = 0)
    (ht : ∀ s ∈ FiniteTest J, ∫ z in s, x.rep z ∂(J.ξ : Measure (Joining.Path Z)) = 0) :
    x = 0 := by
  apply all_events
  apply MeasurableSpace.induction_on_inter
    (C:=fun s _ => ∫ z in s, x.rep z ∂(J.ξ : Measure (Joining.Path Z)) = 0)
    (test_generate _) (test_pi _)
  · simp
  · exact ht
  · intro s hs hi
    rw [setIntegral_compl hs x.int,← B.value,hu,hi,sub_zero]
  intro s hs hm hi
  rw [integral_iUnion hm hs x.int.integrableOn]
  simp [hi]
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
