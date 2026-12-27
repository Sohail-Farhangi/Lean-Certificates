module
public import Revision.XQCompact
public import Revision.XVTower
public import Revision.YBOnce

/-! Section 21.5. The finite cycle criterion is both necessary and sufficient for arbitrary finite lists, on the very same set S. No external positivity or structure premise. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Positive
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight Joining Hull Drive

theorem jointly_intersective {F : List Poly} (h : JointRoot F) : Hit F := by
  apply Progression.hit_of_compact h
  intro G _ _ _ _ _ S t _ _
  exact Layers.tower_hit h S t

theorem joint_iff {X : Set ZeroCase.Ω} (C : ZeroCase.Record X) (F : List Poly) :
    Works C.S F ↔ JointRoot F :=
  ⟨necessary,fun h => (works_iff_hit C _).mpr (jointly_intersective h)⟩


end Katznelson.Lifting.Averaging.Positive
end
