module
public import Revision.XI2Tower
public import Revision.XCTheoremC
public import Revision.XUWitness

/-! All the assertions about one set S, using the generated join and a single product-ergodic uniformly rigid obstruction. -/
@[expose] public section
noncomputable section
namespace Katznelson.Revised
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Drive Hull Lifting Paper

open ZeroCase Lifting.Averaging Lifting.Averaging.Positive

theorem paperC :
    ∃ S : Set ℕ, 0 ∉ S ∧
      (∀ Y, Mixture JoinedTower Y → AdmissibleReturns S Y) ∧
      (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
        (T : System X), T.Minimal → Distal T → OpenReturns S T) ∧
      LinearPointwise S ∧ JointPointwise S ∧
      (∀ F, Works S F ↔ JointRoot F) ∧ ZeroCase.Sections.StrictObstruction S := by
  obtain ⟨X,⟨C⟩⟩ := record_exists
  obtain ⟨h0,hp,ho,hl,hj,_⟩ := sameC C
  exact ⟨C.S,h0,fun Y h => hp Y (h.components.mono fun _ e => e.skew),ho,hl,hj,joint_iff C,
    ZeroCase.Sections.obstruction C⟩

end Katznelson.Revised
end
