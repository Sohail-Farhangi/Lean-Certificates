module
public import Szemeredi.GraphAllPos
public import Szemeredi.ArrayVisible
public import Szemeredi.MomentsPacked
public import Szemeredi.GraphMerge
public import Szemeredi.GraphPanel

@[expose] public section
noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Topology Classical

namespace Szemeredi.Graph.Suffix.Entry

open Szemeredi.Backward
open Szemeredi.Graph.Replicas
open Szemeredi.Seeds.Grid (gridRef gridWit Scene visibleLaw visibleLaw_prob Noise noise Node)
open Szemeredi.Moments.Listing (Family Record originLaw move pack)

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {k d a : ℕ} {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y]
    [BorelSpace Y] [MetrizableSpace Y] [SecondCountableTopology Y] [CompactSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    {D : DiagramAt k d Y} {μ : ProbabilityMeasure (ShiftSpace k)}
    {p : Ultrafilter Gamma} {L : Level D μ a} {S : Selected D a p}
    (K : Hierarchy.Keys D.ref) (R : Entry L S (gridRef K) (gridWit K D.wit))
    (F : Family d (D.Times Gamma))

/-! # Physical rows on the visible old grid with all origin marks retained -/

abbrev sourceFields (i₀ : Fin d) : Fields (film d k Y) μ (d+1) a :=
  (R.adjoin i₀ allPos_inf (fun he => he rfl)
    (split_full K L.hierarchy (S.measurable L))).fields

abbrev marks (S : Selected D a p) (F : Family d (D.Times Gamma)) (l : Bool) :=
  originLaw (if l then Moments.Listing.witness K (production D a).maps F S.q D.wit
    else Moments.Listing.reference K (production D a).maps F S.q)

variable {K}

def feed (l : Bool) (z : space d Y × unitInterval) : film d k Y :=
  (z.1, if l then L.diagonal.x (view 0 z.1) else R.sample.draw (originLabel L S z.1,z.2))

def observe (l : Bool) (z : Scene d Y (Record Y) × unitInterval) :
    film d k Y × Cell (Face d) (Record Y) := (feed R l (z.1.1,z.2),z.1.2)

theorem feed_meas (l : Bool) : Measurable (feed R l) := by
  cases l
  · exact measurable_fst.prodMk (R.sample.hf.comp (measurable_origin.prodMap measurable_id))
  · exact (stack_meas L).comp measurable_fst

theorem observe_meas (l : Bool) : Measurable (observe R l) :=
  ((feed_meas R l).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    (measurable_snd.comp measurable_fst)

variable (K)

def sourceLaw (l : Bool) : ProbabilityMeasure (film d k Y × Cell (Face d) (Record Y)) :=
  ⟨((visibleLaw K Prod.fst (marks K S F l)).prod Rejoin.V).map (observe R l), by
    let _ := visibleLaw_prob K (marks K S F l) measurable_fst
    exact (Measure.isProbabilityMeasure_map_iff (observe_meas R l).aemeasurable).mpr inferInstance⟩

theorem observe_mp (l : Bool) :
    MeasurePreserving (observe R l) ((visibleLaw K Prod.fst (marks K S F l)).prod Rejoin.V)
      (sourceLaw K R F l : Measure (film d k Y × Cell (Face d) (Record Y))) :=
  ⟨observe_meas R l,rfl⟩

end Szemeredi.Graph.Suffix.Entry
