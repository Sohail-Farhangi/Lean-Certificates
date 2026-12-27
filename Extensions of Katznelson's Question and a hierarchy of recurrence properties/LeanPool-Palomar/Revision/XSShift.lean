module
public import Revision.XSScalar
public import Revision.XSPhase

/-! Example at the beginning of Section 21: shifting does not destroy the joint congruence test. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight

namespace Positive
open Drive
def translatedPair : List Poly := [X - 1,(X - 1)^2]

theorem translatedPair_roots : JointRoot translatedPair := by
  intro m _
  exact ⟨1,by simp [translatedPair]⟩

theorem translatedPair_passes {Y : Set ZeroCase.Ω} (C : ZeroCase.Record Y)
    {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z] (T : System Z)
    (ht : T.Minimal) (hd : Distal T) (U : Set Z) (ho : IsOpen U) (hn : U.Nonempty) (L : ℕ) :
    ∃ t ∈ C.S, L < t ∧ ∃ x ∈ U, T ((t:ℤ)-1) x ∈ U ∧ T (((t:ℤ)-1)^2) x ∈ U := by
  obtain ⟨n,h,h',x,hx,he⟩ :=
    (joint_iff C _).mpr translatedPair_roots T ht hd U ho hn L
  exact ⟨n,h,h',x,hx,by simpa [translatedPair] using he⟩
end Positive


end Katznelson.Lifting.Averaging
end
