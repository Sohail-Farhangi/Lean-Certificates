module
public import Szemeredi.GraphMarkOrigin
public import Szemeredi.GraphBase
public import Szemeredi.GraphAppend

/-! # The one-row experiment of Remark 4.11

The initial cell consists solely of the empty-face variable. Its stationary label
is the full projection factor. Forgetting auxiliary coordinates gives a relatively
independent pair over this label, while the witness gives the diagonal pair.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Topology Classical RealInnerProductSpace

namespace Szemeredi.Graph.Suffix.First

open Szemeredi.Backward Szemeredi.Graph.Replicas ProbabilityTheory

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

abbrev Point (k : ℕ) := Cell (Face 1) (ShiftSpace k)

variable {k a : ℕ} {μ : ProbabilityMeasure (ShiftSpace k)} {p : Ultrafilter Gamma}
  (L : Level (basic μ) μ a) (S : Selected (basic μ) a p)
  {α β : ProbabilityMeasure (space 1 (ShiftSpace k))}

theorem old_grid (z : space 1 (ShiftSpace k)) (s : Fin 1 → ℕ) :
    view s z = view 0 z := by
  funext i
  apply congrArg z
  apply Subtype.ext
  funext j
  simp [Seeds.Grid.cell, face_empty]

theorem projection :
    S.ref.op = Q (S.measurable L).comap_le :=
  S.ref.label_projection (S.stationary L).comap_le (S.complete L)

def rows (z : Entry.film 1 k (ShiftSpace k)) : ShiftSpace k × ShiftSpace k :=
  (L.diagonal.x (view 0 z.1),z.2)

theorem rows_meas : Measurable (rows L) :=
  (L.diagonal.mp.measurable.comp ((view_meas _).comp measurable_fst)).prodMk measurable_snd

variable {L S} (R : Entry L S α β)

theorem trace_eq : R.trace =ᵐ[((basic μ).wit : Measure (Point k))] S.label L := by
  change R.trace =ᵐ[((production (basic μ) a).ref : Measure (Point k))] S.label L
  rw [← S.ref.input.map_eq]
  apply (ae_map_iff S.ref.input.measurable.aemeasurable
    (measurableSet_eq_fun R.conclusion.meas (S.measurable L))).mpr
  have hv : S.label L ∘ Prod.snd =ᵐ[(S.ref.law : Measure (Point k × Point k))]
      R.trace ∘ Prod.fst := R.conclusion.value
  filter_upwards [hv, Entry.label_stationary (S := S) (L := L)] with z hz hh
  exact hz.symm.trans hh.symm

include R in
theorem origin_kernel :
    condDistrib Prod.snd Prod.fst (S.ref.law : Measure (Point k × Point k))
      =ᵐ[((basic μ).ref : Measure (Point k))]
      condDistrib id (S.label L) ((basic μ).ref : Measure (Point k)) ∘ S.label L := by
  refine R.conclusion.origin.trans ?_
  filter_upwards [trace_eq R] with z hz
  exact congrArg _ hz

theorem sample_label :
    ((basic μ).ref : Measure (Point k)).map (fun z => (S.label L z,L.diagonal.x z)) =
      ((((basic μ).ref : Measure (Point k)).map (S.label L)).prod Rejoin.V).map
        (fun z => (z.1,R.sample.draw z)) := by
  rw [← R.conclusion.law, ← R.sample.pair]
  apply Measure.map_congr
  filter_upwards [trace_eq R] with z hz
  exact Prod.ext hz.symm rfl

/-- Both draws use the very same sampler. Its joint law with the label is
given by `sample_label`, and the two auxiliary variables are independent. -/
theorem independent_pair :
    (R.ref : Measure (Entry.film 1 k (ShiftSpace k))).map (rows L) =
      ((((basic μ).ref : Measure (Point k)).map (S.label L)).prod
        (Rejoin.V.prod Rejoin.V)).map
          (fun z => (R.sample.draw (z.1,z.2.2), R.sample.draw (z.1,z.2.1))) := by
  have hm : IsProbabilityMeasure (((basic μ).ref : Measure (Point k)).map (S.label L)) :=
    (Measure.isProbabilityMeasure_map_iff (S.measurable L).aemeasurable).mpr inferInstance
  rw [← Rejoin.reverse_law (S.measurable L) L.diagonal.mp.measurable R.sample.hf
    R.sample.hf (sample_label R)]
  have hv := (R.grid.reference 0).prod (MeasurePreserving.id Rejoin.V)
  have ht := R.sample.drawn (π := (α : Measure _))
    (Entry.measurable_origin (L := L) (S := S))
  have hg : Measurable (fun z : Point k × unitInterval =>
      (L.diagonal.x z.1,R.sample.draw (S.label L z.1,z.2))) :=
    (L.diagonal.mp.measurable.comp measurable_fst).prodMk
      (R.sample.hf.comp ((S.measurable L).prodMap measurable_id))
  exact (Measure.map_map (rows_meas L) ht.measurable).trans
    ((Measure.map_map hg hv.measurable).symm.trans (congrArg _ hv.map_eq))

include R in
theorem diagonal_pair :
    (Entry.wit L β : Measure (Entry.film 1 k (ShiftSpace k))).map (rows L) =
      (μ : Measure (ShiftSpace k)).map (fun x => (x,x)) := by
  have ht := L.diagonal.mp.comp R.grid.witness
  have hg : Measurable (fun x : ShiftSpace k => (x,x)) := measurable_id.prodMk measurable_id
  rw [← (Entry.stack_mp (L := L) β).map_eq, Measure.map_map (rows_meas L) (Entry.stack_meas L)]
  exact (Measure.map_map hg ht.measurable).symm.trans (congrArg _ ht.map_eq)

end Szemeredi.Graph.Suffix.First
