module
public import Revision.Pointwise
public import Revision.Failure

/-! The pointwise part of Theorem C with the complete witness; C(1) requires the additional lifting argument. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler


theorem theoremC_pointwise :
    ∃ S : Set ℕ, 0 ∉ S ∧ LinearPointwise S ∧ Witness S := by
  obtain ⟨X,⟨C⟩⟩ := record_exists
  exact ⟨C.S,fun h => (lt_irrefl 0) h.1,C.pointwise,C.witness⟩

end Katznelson.ZeroCase
end
