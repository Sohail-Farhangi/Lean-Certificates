module
public import Szemeredi.GraphSourcePair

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

/-! # The finite-time experiments converge to the marked visible-grid laws -/

open Szemeredi.Seeds.Grid (refresh refresh_origin refresh_mp gridRef_eq scene_mp)
open Szemeredi.Moments.Listing (unpack unpack_meas pack_meas move_meas reference_stable witness_stable)
open Hierarchy (extended uniform)

abbrev supply (d : ℕ) := (noise (Node d)).prod Rejoin.V

def rebuild (l : Bool) (z : Cell (Face d) Y × Noise d × unitInterval) : film d k Y :=
  feed R l (refresh K (z.1,z.2.1),z.2.2)

theorem rebuild_old (l : Bool) (z : Cell (Face d) Y × Noise d × unitInterval) :
    view 0 (rebuild K R l z).1 = z.1 :=
  refresh_origin K (z.1,z.2.1)

theorem rebuild_mp (i₀ : Fin d) (l : Bool) :
    MeasurePreserving (rebuild K R l)
      ((D.input l : Measure (Cell (Face d) Y)).prod (supply d))
      ((sourceFields K R i₀).side l : Measure (film d k Y)) := by
  cases l
  · have hh : Hierarchy D.ref D.ref := by
      refine ⟨L.hierarchy.relative,?_,fun _ => rfl⟩
      intro i j hj
      obtain ⟨f,hf,he,_⟩ := L.hierarchy.restrict i j hj
      exact ⟨f,hf,he,he⟩
    have hm := refresh_mp K hh
    rw [gridRef_eq K L.hierarchy] at hm
    have hf : MeasurePreserving (feed R false)
        ((gridRef K : Measure (space d Y)).prod Rejoin.V)
        (R.ref : Measure (film d k Y)) := R.sample.drawn measurable_origin
    exact hf.comp ((hm.prod (MeasurePreserving.id Rejoin.V)).comp
      (measurePreserving_prodAssoc _ _ _).symm)
  · have hf : MeasurePreserving (feed R true)
        ((gridWit K D.wit : Measure (space d Y)).prod Rejoin.V)
        (wit L (gridWit K D.wit) : Measure (film d k Y)) :=
      (stack_mp _).comp measurePreserving_fst
    exact hf.comp (((refresh_mp K L.hierarchy).prod (MeasurePreserving.id Rejoin.V)).comp
      (measurePreserving_prodAssoc _ _ _).symm)

theorem rebuilt_mp (l : Bool) :
    MeasurePreserving (fun z => (rebuild K R l ((unpack z.1).1,z.2),z.1))
      ((marks K S F l : Measure (Cell (Face d) (Record Y))).prod (supply d))
      (sourceLaw K R F l : Measure (film d k Y × Cell (Face d) (Record Y))) := by
  let _ := visibleLaw_prob K (marks K S F l) measurable_fst
  exact (observe_mp K R F l).comp
    (((scene_mp K (marks K S F l) measurable_fst).prod (MeasurePreserving.id Rejoin.V)).comp
      (measurePreserving_prodAssoc _ _ _).symm)

variable (i₀ : Fin d) (f : Face d → Y → ShiftSpace k)

omit [Nonempty Y] in
theorem source_stable (h : Hierarchy D.ref D.wit) (hf : ∀ i, Measurable (f i)) (l : Bool) :
    Moments.Listing.Stable (extended (D.input l))
      (marks K S F l : Measure (Cell (Face d) (Record Y)))
      Prod.fst (fun s => pack f ∘ move K (production D a).maps F s)
      (Prod.fst ∘ unpack) (pack f) (S.q : Filter _) := by
  cases l
  · exact reference_stable K (production D a).maps F S.q h D.href D.hwit f hf
  · exact witness_stable K (production D a).maps F S.q h D.href D.hwit f hf

theorem source_converge (hf : ∀ i, Measurable (f i)) (l : Bool) :
    Tendsto (fun s =>
      (Bits.independent (uniform (Face d)) ((sourceFields K R i₀).side l)).map
        (fun z => ((sourceFields K R i₀).name z.1,
          pack f (move K (production D a).maps F s (view 0 z.1.1,z.2)))))
      (S.q : Filter _) (𝓝 ((sourceLaw K R F l).map
        (fun z => ((sourceFields K R i₀).name z.1,pack f z.2)))) :=
  combine_source (source_stable K F f L.hierarchy hf l) (measurable_fst.comp unpack_meas)
    (pack_meas hf) (fun s => (pack_meas hf).comp (move_meas K (production D a).maps F s))
    (rebuild_mp K R i₀ l) ((view_meas 0).comp measurable_fst) (rebuild_old K R l)
    (sourceFields K R i₀).name_meas (rebuilt_mp K R F l)

end Szemeredi.Graph.Suffix.Entry
