module
public import Szemeredi.GraphMarkPhysical

/-! # Recovery of the origin on each of the two coupled inputs -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter TopologicalSpace MeasurableSpace
open scoped Classical

namespace Szemeredi.Graph.Suffix.Entry

open Szemeredi.Backward
open Szemeredi.Seeds.Grid (gridRef gridWit each each_meas visibleLaw scenario)
open Szemeredi.Moments.Listing (Family Record originLaw before after before_meas after_meas
  center_graphs center_outputs center_inputs)

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {k d a : ℕ} {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y]
    [BorelSpace Y] [MetrizableSpace Y] [SecondCountableTopology Y] [CompactSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    {D : DiagramAt k d Y} {μ : ProbabilityMeasure (ShiftSpace k)}
    {p : Ultrafilter Gamma} {L : Level D μ a} {S : Selected D a p}
    (K : Hierarchy.Keys D.ref) (R : Entry L S (gridRef K) (gridWit K D.wit))
    (F : Family d (D.Times Gamma))

open Seeds.Grid (visibleLaw_marks visibleLaw_prob visibleLaw_origin
  cell total Scene Extra Full Success)

def labelAt (l : Bool) (x : Cell (Face d) Y) : Alphabet k :=
  if l then R.trace x else S.label L x

theorem mark_origin (l : Bool) :
    ∀ᵐ z ∂(marks K S F l : Measure (Cell (Face d) (Record Y))),
      S.label L (each after z) = labelAt K R l (each before z) := by
  cases l
  · exact (mark_label (S := S) (L := L) K F).mono fun _ h => h.symm
  · exact mark_trace K R F

theorem origin_agreement (l : Bool)
    {U : Scene d Y (Record Y) × Extra d → Full d Y}
    (h : Success K (marks K S F l) (S.label L) before after U) :
    ∀ᵐ z ∂scenario K before (marks K S F l),
      S.label L (U z ∘ cell 0) = labelAt K R l (z.1.1 ∘ cell 0) := by
  let ξ := marks K S F l
  have hξ := visibleLaw_prob K ξ before_meas
  have hp : MeasurePreserving Prod.fst (scenario K before ξ) (visibleLaw K before ξ) :=
    measurePreserving_fst
  have hm := (visibleLaw_marks K ξ before_meas).comp hp
  filter_upwards [hp.quasiMeasurePreserving.ae (visibleLaw_origin K ξ before_meas),
    hm.quasiMeasurePreserving.ae (mark_origin K R F l),h.center] with z ho he hu
  change z.1.1 ∘ cell 0 = each before z.1.2 at ho
  rw [hu,ho]
  exact he

theorem cell_labels (l : Bool)
    {U : Scene d Y (Record Y) × Extra d → Full d Y}
    (h : Success K (marks K S F l) (S.label L) before after U) :
    ∀ᵐ z ∂scenario K before (marks K S F l), ∀ s : Fin d → ℕ,
      S.label L (U z ∘ cell s) =
        if s = 0 then labelAt K R l (z.1.1 ∘ cell 0)
        else S.label L (z.1.1 ∘ cell s) := by
  refine ae_all_iff.mpr fun s => ?_
  by_cases hs : s = 0
  · subst s
    simp only [ite_true]
    exact origin_agreement K R F l h
  simp only [ite_eq_right hs]
  exact h.labels s hs

theorem physical_agrees (l : Bool) :
    ∀ᵐ z ∂(visibleLaw K before (marks K S F l)).prod Rejoin.V,
      (feed R l (z.1.1,z.2)).2 = physical R l (z.1.2,z.2) := by
  let ξ := marks K S F l
  have hξ := visibleLaw_prob K ξ before_meas
  have hp : MeasurePreserving Prod.fst ((visibleLaw K before ξ).prod Rejoin.V)
      (visibleLaw K before ξ) := measurePreserving_fst
  filter_upwards [hp.quasiMeasurePreserving.ae (visibleLaw_origin K ξ before_meas)] with z hz
  change z.1.1 ∘ cell 0 = each before z.1.2 at hz
  exact congrArg (fun w => if l then L.diagonal.x w else R.sample.draw (S.label L w,z.2)) hz

end Szemeredi.Graph.Suffix.Entry
