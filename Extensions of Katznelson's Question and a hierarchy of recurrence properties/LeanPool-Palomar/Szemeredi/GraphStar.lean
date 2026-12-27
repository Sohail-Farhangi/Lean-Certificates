module
public import Szemeredi.GraphHood
public import Szemeredi.GraphSegment
public import Szemeredi.ArrayVisible
public import Szemeredi.MomentsEncode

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

/-! # Local observations on the starred faces -/

abbrev live : Fields (film d k Y) μ (d+1) a :=
  (R.adjoin i₀ allPos_inf (fun he => he rfl) (split_full K L.hierarchy (S.measurable L))).fields

theorem full_field (j : Face d) :
    (R.live i₀).M (full j) = (field Y (segment j)).comap Prod.fst := by
  have h : full j ≠ topFace d := by
    intro he
    have h := full_star j
    rw [he,topFace,opposite_zero] at h
    exact bare_plain _ h
  change Root.attach (layers (S.label L) allPos) (topFace d) _ (full j) = _
  simp only [Root.attach,h,ite_false,layers,Split.combined,full_star,ite_true,full_tail,scope_segment]

theorem old_view (j : Face d) :
    Measurable[(R.live i₀).M (full j),field Y (Iic j)] (fun z => view 0 z.1) := by
  rw [R.full_field i₀,← scope_segment]
  have hm := origin_scope (Y := Y) j
  exact hm.comp (Measurable.of_comap_le le_rfl)

abbrev data (d : ℕ) (Y : Type) := Cell (Face d) (Record Y)
abbrev Frame (d k : ℕ) (Y : Type) := film d k Y × data d Y

def wrap (f : Face d → Y → ShiftSpace k) (z : data d Y) :=
  mask (Classical.arbitrary (B k)) (Moments.Listing.pack f z)

theorem wrap_meas {f : Face d → Y → ShiftSpace k} (hf : ∀ i, Measurable (f i)) :
    Measurable (wrap f) := (mask_meas _).comp (Moments.Listing.pack_meas hf)

theorem recover (f : Face d → Y → ShiftSpace k) (t : Face d) :
    Measurable[room (T := Extra d) (R.live i₀) (wrap f) (full t),field (Record Y) (Iic t)]
      (fun z => z.1.2) := by
  refine room_marks _ _ _ fun i hi =>
    ⟨Moments.Listing.decode,Moments.Listing.decode_meas,fun z => ?_⟩
  simp only [wrap,mask,full_le.mpr hi,ite_true,Moments.Listing.pack,Moments.Listing.decode_encode]

end Entry
end Suffix
end Szemeredi.Graph
