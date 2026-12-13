module
public import Szemeredi.ArrayNode
public import Szemeredi.GraphHierarchy

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Szemeredi.Moments.Grid

open Szemeredi.Graph (Cell Face coordinate field)
open Szemeredi.Seeds (RelativeTo)
open Szemeredi.Seeds.Grid (Node cell rename origin)

variable {d : ℕ} {X : Type} [MeasurableSpace X]

/-- The two infinite input experiments used to prove the stationary trace.
Only a node with a nonzero index has to be fresh under the witness law. -/
structure GridLaw (ρ ν : ProbabilityMeasure (Cell (Face d) X))
    (α β : ProbabilityMeasure (Cell (Node d) X)) : Prop where
  reference : ∀ s : Fin d → ℕ, MeasurePreserving (fun x => x ∘ cell s)
    (α : Measure (Cell (Node d) X)) (ρ : Measure (Cell (Face d) X))
  witness : MeasurePreserving (fun x => x ∘ cell 0)
    (β : Measure (Cell (Node d) X)) (ν : Measure (Cell (Face d) X))
  off : ∀ s : Fin d → ℕ, s ≠ 0 → MeasurePreserving (fun x => x ∘ cell s)
    (β : Measure (Cell (Node d) X)) (ρ : Measure (Cell (Face d) X))
  reference_fresh : ∀ j : Node d,
    RelativeTo (α : Measure (Cell (Node d) X)) (coordinate X j)
      (field X {i | ¬ j ≤ i}) (field X (Iio j))
  witness_fresh : ∀ j : Node d, ¬ origin j →
    RelativeTo (β : Measure (Cell (Node d) X)) (coordinate X j)
      (field X {i | ¬ j ≤ i}) (field X (Iio j))
  exchange : ∀ σ : Fin d → Equiv.Perm ℕ,
    MeasurePreserving (fun x => x ∘ rename σ)
      (α : Measure (Cell (Node d) X)) (α : Measure (Cell (Node d) X))

end Szemeredi.Moments.Grid
