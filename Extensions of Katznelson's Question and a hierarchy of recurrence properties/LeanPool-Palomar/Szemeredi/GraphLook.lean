module
public import Szemeredi.GraphAt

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

open Hierarchy (Aux uniform)
open Moments.Listing (move move_local pack encode_meas)

/-! # Reading the old rows and the new identity row -/

abbrev Port (d k : ℕ) := FaceCode k × Mask d (B k)

def readRow (r : Fin (d+1)) : Port d k → ShiftSpace k :=
  Fin.cases ((R.live i₀).read 0 ∘ Prod.fst) (fun i z => (z.2 (opposite i)).2.2.2) r

theorem read_succ (r : Fin d) :
    R.readRow i₀ r.succ = fun z => (z.2 (opposite r)).2.2.2 := by simp [readRow]

theorem read_cont (r : Fin d) : Continuous (R.readRow i₀ r.succ) := by
  rw [R.read_succ]; fun_prop

theorem read_meas (r : Fin (d+1)) : Measurable (R.readRow i₀ r) := by
  induction r using Fin.cases with
  | zero => exact ((R.live i₀).read_meas 0).comp measurable_fst
  | succ r => exact (R.read_cont i₀ r).measurable

theorem row_succ (r : Fin d) (z : film d k Y) :
    (R.live i₀).row r.succ z = D.rows (view 0 z.1) r :=
  Adjoin.rows_old (R.adjoin i₀ allPos_inf (fun he => he rfl) (split_full K L.hierarchy (S.measurable L))) r z

variable {f : Face d → Y → ShiftSpace k} (he : ∀ i, f (opposite i) = D.row i)

include he in
theorem project (r : Fin d) (z : film d k Y) (w : data d Y) :
    R.readRow i₀ r.succ ((R.live i₀).name z (opposite r.succ),wrap f w (opposite r.succ)) =
      D.rows (each after w) r := by
  rw [R.read_succ]
  simp only [opposite_succ,wrap,mask,le_refl,ite_true,pack,Moments.Listing.encode,he,
    Diagram.rows,L.geometry]
  rfl

include he in
theorem realization (hs : good K L S F W) (r : Fin (d+1)) :
    ∀ᵐ z ∂((sourceLaw K R F false : Measure (Frame d k Y)).prod (total d)),
      R.readRow i₀ r (window (R.live i₀) (wrap f) (opposite r) z).1 = (R.live i₀).row r (perform K W z) := by
  induction r using Fin.cases with
  | zero =>
    refine Eventually.of_forall fun z => ?_
    exact (R.live i₀).read_name 0 z.1.1
  | succ r =>
    filter_upwards [R.perform_center F hs false] with z hz
    rw [R.row_succ,hz]
    exact R.project i₀ he r z.1.1 z.1.2

theorem origin_mp :
    MeasurePreserving (fun z : film d k Y × Aux (Face d) => view 0 z.1.1)
      (((R.live i₀).ρ : Measure _).prod (uniform (Face d))) (D.ref : Measure _) :=
  (R.grid.reference 0).comp ((R.sample.project measurable_origin).comp measurePreserving_fst)

end Entry
end Suffix
end Szemeredi.Graph
