module
public import Revision.UFBase
public import Revision.UFCyclic

/-! Induction for all countable stages, then closedness for all prescribed motions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



open TopologicalSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [FirstCountableTopology G] {T : G} {Y : Process}

theorem tower_integers (h : Place T T) (hy : DistalTower Y) (a : ℤ) : Good T Y (T^a) := by
  induction hy generalizing a with
  | point hz => exact good_integers (ergodic_point hz) (point_good hz h) a
  | step _ hz s ih => exact lemma16_2_cyclic s hz ih (cyclic_of_place h) a
  | limit X _ b ih =>
    apply Levels.lift_limit b
    rintro _ ⟨i,rfl⟩
    exact ih i a

theorem tower_closure (h : Place T T) (hy : DistalTower Y) {g : G}
    (hg : g ∈ closure (Set.range fun i : ℤ => T ^ i)) : Good T Y g := by
  refine closure_minimal (s:=Set.range fun i : ℤ => T ^ i) ?_ (closed T Y) hg
  rintro _ ⟨i,rfl⟩
  exact tower_integers h hy i

end Katznelson.Lifting
end
