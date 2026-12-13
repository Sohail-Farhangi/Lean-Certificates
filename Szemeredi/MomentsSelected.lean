module

public import Szemeredi.MomentsWitness
public import Szemeredi.GraphDiagonal

@[expose] public section
noncomputable section
open MeasureTheory Filter TopologicalSpace
open scoped Topology
namespace Szemeredi.Graph.Suffix.Selected

open Szemeredi.Moments.Grid (GridLaw Entry)
open Szemeredi.Seeds.Grid (Node)

/-! ## Entrance and equivariance for a selected idempotent -/

variable {k d a : ℕ} {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y]
    [BorelSpace Y] [MetrizableSpace Y] [SecondCountableTopology Y] [CompactSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    {D : DiagramAt k (d+1) Y} {μ : ProbabilityMeasure (ShiftSpace k)}
    {p : Ultrafilter Gamma} (L : Level D μ a) (S : Selected D a p)
    {α β : ProbabilityMeasure (Cell (Node (d+1)) Y)}

set_option maxHeartbeats 1500000 in
theorem witness_entry (H : GridLaw D.ref D.wit α β) :
    ∃ ℓ, Entry (limit S.q ((production D a).maps.motion.graph D.wit)) D.ref D.wit α β
      (S.label L) ℓ ∧
      ∀ g, ∀ᵐ w ∂(D.wit : Measure _),
        ℓ (D.applyMaps (L.exterior.rep g) w) = roll g (ℓ w) := by
  have hs := (Presentation.admissible_iff.mp S.ok).2.2
  obtain ⟨ℓ,he⟩ := H.entry (D := (production D a).maps) L.hierarchy D.href D.hwit
    hs.1 hs.2 S.idem (S.stationary L) (S.complete L)
  refine ⟨ℓ,he,fun g => ?_⟩
  exact he.equivariant H (L.exterior.wit g).measurable (roll_meas g)
    (L.exterior.preserve g (Replicas.reference H) (L.exterior.ref g))
    (L.exterior.preserve g (Replicas.witness H) (L.exterior.wit g))
    (L.exterior.read_lift g) (S.equivariant L g)

end Szemeredi.Graph.Suffix.Selected
