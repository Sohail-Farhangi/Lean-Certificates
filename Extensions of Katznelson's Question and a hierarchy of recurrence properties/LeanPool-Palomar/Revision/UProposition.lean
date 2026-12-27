module
public import Revision.UFTower
public import Revision.UFCaptures
public import Revision.PointResult

/-! Proposition 20.1 and the combined conclusions for systems presented by distal towers. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



open Hull Motion ZeroCase

theorem proposition20_1 {X : Set Ω} (C : ZeroCase.Record X)
    {g : Motion X} (hg : g ∈ C.G) {Y : Process} (hy : DistalTower Y) :
    Good (go C.T 1) Y g := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp C.closed.isCompact
  exact tower_closure (zero_placement C) hy hg

theorem tower_returns {X : Set Ω} (C : ZeroCase.Record X)
    {Y : Process} (hy : DistalTower Y) : AdmissibleReturns C.S Y := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp C.closed.isCompact
  apply admissible_of_good (captures C)
  apply proposition20_1 C _ hy
  exact subset_closure ⟨1,zpow_one _⟩

theorem tower_witness :
    ∃ S : Set ℕ, 0 ∉ S ∧ (∀ Y, DistalTower Y → AdmissibleReturns S Y) ∧
      LinearPointwise S ∧ ZeroCase.Witness S := by
  obtain ⟨X,⟨C⟩⟩ := record_exists
  exact ⟨C.S,fun h => (lt_irrefl 0) h.1,fun _ => tower_returns C,C.pointwise,C.witness⟩

end Katznelson.Lifting
end
