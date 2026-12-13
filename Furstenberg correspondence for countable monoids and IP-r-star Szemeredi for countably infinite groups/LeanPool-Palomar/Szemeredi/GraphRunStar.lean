module
public import Szemeredi.GraphStar
public import Szemeredi.MomentsMove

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

/-! # Acting only on the visible part of the grid -/

variable {W : Seeds.Grid.Trial d (Record Y) → space d Y}

def scatter (z : Frame d k Y × Extra d) : Scene d Y (Record Y) × Extra d :=
  ((z.1.1.1,z.1.2),z.2)

def perform (K : Hierarchy.Keys D.ref) (W : Seeds.Grid.Trial d (Record Y) → space d Y)
    (z : Frame d k Y × Extra d) : film d k Y :=
  (visibleRule K W (scatter z),z.1.1.2)

theorem perform_meas (hu : uses W) : Measurable (perform K W) := by
  have h : Measurable (scatter (d := d) (k := k) (Y := Y)) := by unfold scatter; fun_prop
  exact ((hu.visible_meas K).comp h).prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst))

theorem star_local (f : Face d → Y → ShiftSpace k) (hu : uses W) (t : Face d) :
    Measurable[room (R.live i₀) (wrap f) (full t),(R.live i₀).M (full t)]
      (perform K W) := by
  have hx := room_static (T := Extra d) (R.live i₀) (wrap f) (full t)
  have hm := R.recover i₀ f t
  have he := room_fresh (T := Extra d) (R.live i₀) (wrap f) (full t)
  rw [R.full_field i₀] at hx ⊢
  refine Measurable.of_comap_le ?_
  rw [MeasurableSpace.comap_comp,comap_field]
  refine iSup_le fun u => iSup_le fun h => ?_
  have h1 : Measurable[room (T := Extra d) (R.live i₀) (wrap f) (full t),
      field Y (segment (Seeds.Grid.zeroSupport u))] (fun z => z.1.1.1) := by
    have hl : segment (Seeds.Grid.zeroSupport u) ⊆ segment t := fun _ hy =>
      le_trans hy (show Seeds.Grid.zeroSupport u ≤ t from h)
    apply Measurable.of_comap_le
    rw [show (fun z : Frame d k Y × Extra d => z.1.1.1) =
      Prod.fst ∘ (fun z => z.1.1) from rfl,← MeasurableSpace.comap_comp]
    exact (MeasurableSpace.comap_mono (MeasurableSpace.comap_mono (Moments.Grid.field_mono hl))).trans
      hx.comap_le
  have h2 := hm.mono le_rfl (Moments.Grid.field_mono (Iic_subset_Iic.mpr
    (show Seeds.Grid.zeroSupport u ≤ t from h)))
  have hf := (hu.visible K u).comp ((h1.prodMk h2).prodMk he)
  exact hf.comap_le

end Entry
end Suffix
end Szemeredi.Graph
