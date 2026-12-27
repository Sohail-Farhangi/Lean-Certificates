module
public import Revision.XCTracks
public import Revision.JResults
public import Revision.YRSingle
public import Revision.YBJoint

/-! Theorem C and the simultaneous pointwise refinement. The last clauses separate the unnumbered polynomial application of §21 from the three assertions of the theorem. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Drive Hull Stack ZeroCase
open Averaging Averaging.Positive

def CompleteC (S : Set ℕ) :=
  0 ∉ S ∧ (∀ Y, ByComponents SkewTower Y → AdmissibleReturns S Y) ∧
    (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
      (T : System X), T.Minimal → Distal T → OpenReturns S T) ∧
    LinearPointwise S ∧ JointPointwise S ∧ ZeroCase.Witness S

theorem sameC {X : Set ZeroCase.Ω} (C : ZeroCase.Record X) : CompleteC C.S := by
  have hp : ∀ Y, ByComponents SkewTower Y → AdmissibleReturns C.S Y :=
    fun _ => component_transfer (fun _ => skew_tower_returns C)
  exact ⟨fun h => (lt_irrefl 0) h.1,hp,fun _ => distal_open hp,C.pointwise,C.joint,C.witness⟩

theorem fullC :
    ∃ S : Set ℕ, CompleteC S ∧
      (∀ F, Works S F ↔ Hit F) ∧ (∀ F, Works S F ↔ JointRoot F) := by
  obtain ⟨X,⟨C⟩⟩ := record_exists
  exact ⟨C.S,sameC C,works_iff_hit C,joint_iff C⟩


end Katznelson.Lifting
end
