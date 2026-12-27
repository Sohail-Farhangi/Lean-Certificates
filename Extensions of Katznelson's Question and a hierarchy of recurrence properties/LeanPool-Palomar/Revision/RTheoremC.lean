module
public import Revision.RStep
public import Revision.UResults

/-! Theorem C: towers through arbitrary compact skew covers, with the same pointwise and negative conclusions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


inductive SkewTower : Process → Prop where
  | point {Z : Process} (hz : Subsingleton Z.Y) : SkewTower Z
  | step {Z Y : Process} (h : SkewTower Z) (hz : Z.Ergodic) (s : SkewStep Z Y) :
      SkewTower Y
  | limit {Y : Process} {I : Type} [Countable I] (X : I → Process)
      (h : ∀ i, SkewTower (X i)) (a : Levels.Approx Y (fun Z => ∃ i, X i = Z)) :
      SkewTower Y

open TopologicalSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [FirstCountableTopology G] {T : G} {Y : Process}

theorem skew_tower_integers (h : Place T T) (hy : SkewTower Y) (a : ℤ) : Good T Y (T^a) := by
  induction hy generalizing a with
  | point hz => exact good_integers (ergodic_point hz) (point_good hz h) a
  | step _ hz s ih => exact skew16_2_cyclic s hz ih (cyclic_of_place h) a
  | limit X _ b ih =>
    apply Levels.lift_limit b
    rintro _ ⟨i,rfl⟩
    exact ih i a

theorem skew_tower_closure (h : Place T T) (hy : SkewTower Y) {g : G}
    (hg : g ∈ closure (Set.range fun i : ℤ => T ^ i)) : Good T Y g := by
  refine closure_minimal (s:=Set.range fun i : ℤ => T ^ i) ?_ (closed T Y) hg
  rintro _ ⟨i,rfl⟩
  exact skew_tower_integers h hy i

open Hull Motion ZeroCase

theorem skew_proposition20_1 {X : Set Ω} (C : ZeroCase.Record X)
    {g : Motion X} (hg : g ∈ C.G) {Y : Process} (hy : SkewTower Y) :
    Good (go C.T 1) Y g := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp C.closed.isCompact
  exact skew_tower_closure (zero_placement C) hy hg

theorem skew_tower_returns {X : Set Ω} (C : ZeroCase.Record X)
    {Y : Process} (hy : SkewTower Y) : AdmissibleReturns C.S Y := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp C.closed.isCompact
  apply admissible_of_good (captures C)
  apply skew_proposition20_1 C _ hy
  exact subset_closure ⟨1,zpow_one _⟩

theorem skew_tower_witness :
    ∃ S : Set ℕ, 0 ∉ S ∧ (∀ Y, SkewTower Y → AdmissibleReturns S Y) ∧
      LinearPointwise S ∧ ZeroCase.Witness S := by
  obtain ⟨X,⟨C⟩⟩ := record_exists
  exact ⟨C.S,fun h => (lt_irrefl 0) h.1,fun _ => skew_tower_returns C,C.pointwise,C.witness⟩

open ZeroCase Hull Stack Drive
theorem all_skew_tower_conclusions :
    ∃ S : Set ℕ, 0 ∉ S ∧ (∀ Y, ByComponents SkewTower Y → AdmissibleReturns S Y) ∧
      LinearPointwise S ∧ ZeroCase.Witness S := by
  obtain ⟨S,hz,hp,hl,hn⟩ := skew_tower_witness
  exact ⟨S,hz,fun _ => component_transfer hp,hl,hn⟩

end Katznelson.Lifting
end
