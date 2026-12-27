module
public import Szemeredi.GraphRun
public import Szemeredi.GraphMarkPhysical
public import Szemeredi.GraphSourcePair

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
namespace Suffix

open Replicas

variable {k d a : ℕ} {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y]
    [BorelSpace Y] [MetrizableSpace Y] [SecondCountableTopology Y] [CompactSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    {D : DiagramAt k d Y} {μ : ProbabilityMeasure (ShiftSpace k)}
    {p : Ultrafilter Gamma} {α β : ProbabilityMeasure (space d Y)}
    (L : Level D μ a) (S : Selected D a p)


namespace Entry

open Parts MeasurableSpace
open Seeds.Grid (gridRef gridWit Scene Extra total uses visibleRule segment sceneInfo)
open Moments.Listing (Record B)

variable {L S} {K : Hierarchy.Keys D.ref} (R : Entry L S (gridRef K) (gridWit K D.wit))
    (i₀ : Fin d)

set_option linter.unusedSectionVars false

open Seeds.Grid (visibleLaw scenario Success visibleLaw_prob each)
open Moments.Listing (Family before after before_meas after_meas)
variable {W : Seeds.Grid.Trial d (Record Y) → space d Y}
    (F : Family d (D.Times Gamma))

/-! # Both input laws produce the very same reference output -/

theorem perform_mp (hu : uses W) (hs : good K L S F W) (l : Bool) :
    MeasurePreserving (perform K W)
      ((sourceLaw K R F l : Measure (Frame d k Y)).prod (total d)) (R.ref : Measure _) := by
  let _ := visibleLaw_prob K (marks K S F l) before_meas
  let _ := visibleLaw_prob K (marks K S F l) after_meas
  have h := ((observe_mp K R F l).prod (MeasurePreserving.id (total d))).comp swap_right
  have hp := (film_physical K R F l).comp (((hs l).output).prod (MeasurePreserving.id Rejoin.V))
  apply Seeds.Grid.push_mp h (perform_meas hu)
  refine ⟨(perform_meas hu).comp h.measurable,?_⟩
  refine (Measure.map_congr ?_).trans hp.map_eq
  have h0 := Seeds.Grid.visibleLaw_origin K (marks K S F l) before_meas
  have he := ((measurePreserving_fst (μ := visibleLaw K before (marks K S F l)) (ν := total d)).comp
    (measurePreserving_fst (ν := Rejoin.V))).quasiMeasurePreserving.ae h0
  filter_upwards [he] with z hz
  refine Prod.ext rfl ?_
  change (feed R l (z.1.1.1,z.2)).2 = physical R l (z.1.1.2,z.2)
  change view 0 z.1.1.1 = each before z.1.1.2 at hz
  simp only [feed,physical,originLabel,Function.comp_apply,hz]

end Entry
end Suffix
end Szemeredi.Graph
