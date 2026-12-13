module
public import Szemeredi.MomentsFamily

@[expose] public section
noncomputable section
open MeasureTheory Filter Set MeasurableSpace TopologicalSpace
open scoped Topology Classical
namespace Szemeredi.Moments.Listing

open Szemeredi.Graph (Cell Face FaceAction coordinate field Hierarchy Motion field_le)
open Szemeredi.Seeds (RelativeTo localField le_localField observed observed_pi Obs readBit Lists)
open Szemeredi.Seeds.Grid (Node support cell address origin support_cell cell_address cell_of_le
  Noise noise Full roll gridRef rename rename_cell proper independent_fields)
open Szemeredi.Graph.Hierarchy (Keys Aux)

variable {d : ℕ} {S X : Type}

open Szemeredi.Seeds.Table (event event_meas)

open Szemeredi.Seeds.Grid (activeAt erase erase_below not_below_erase common_below)
open Szemeredi.Graph (comap_field coord_le relative_map)


/-! ## The entire masked record is a hierarchy -/

abbrev Record (X : Type) := X × X × (ℕ → Bool)

def old (z : Full d (Record X)) : Full d X := fun u => (z u).1

def newGrid (z : Full d (Record X)) : Full d X := fun u => (z u).2.1

theorem old_meas [MeasurableSpace X] : Measurable (old (d := d) (X := X)) :=
  Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)

theorem newGrid_meas [MeasurableSpace X] : Measurable (newGrid (d := d) (X := X)) :=
  Measurable.of_eval fun i => measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i))

namespace Family

variable (F : Family d S)

theorem parents (u : Node d) :
    (⨆ i, F.node ((shape d).lower u i)) = localField F.node (Iio u) := by
  apply le_antisymm
  · refine iSup_le fun i => le_localField F.node (show (shape d).lower u i ∈ Iio u from ?_)
    exact lt_of_le_not_ge (show erase u (activeAt u i).val ≤ u from erase_below u _) (not_below_erase _ (activeAt u i).prop)
  refine iSup_le fun j => iSup_le fun hj => ?_
  have hv : j < u := hj
  obtain ⟨i,hi⟩ := common_below (u := u) (v := j) hv.not_ge
  exact le_iSup_of_le i (F.monotone (hi j (Szemeredi.Seeds.Grid.below_refl j) hv.le))

theorem relative (q : Ultrafilter S) (u : Node d) :
    RelativeTo (F.lists.law (lawSeeds d) q : Measure F.Space) (F.node u)
      (localField F.node {v | ¬ u ≤ v}) (localField F.node (Iio u)) := by
  rw [← F.parents]
  exact F.hierarchy q u

variable [mx : MeasurableSpace X] {x y : Node d → F.Space → X}

def assemble (x y : Node d → F.Space → X) (z : F.Space) (u : Node d) : Record X :=
  (x u z,y u z,F.bits z u)

theorem assemble_field (hx : ∀ u, Measurable[F.node u] (x u))
    (hy : ∀ u, Measurable[F.node u] (y u)) (u : Node d) :
    observed (fun z => F.assemble x y z u) = F.node u := by
  rw [show (fun z => F.assemble x y z u) = (fun z => (x u z,y u z,F.bits z u)) from rfl,
    Szemeredi.Seeds.observed_pair,Szemeredi.Seeds.observed_pair,F.bits_field]
  rw [sup_eq_right.mpr (hy u).comap_le,sup_eq_right.mpr (hx u).comap_le]

theorem assemble_meas (hx : ∀ u, Measurable[F.node u] (x u))
    (hy : ∀ u, Measurable[F.node u] (y u)) : Measurable (F.assemble x y) :=
  Measurable.of_eval fun u => measurable_iff_comap_le.mpr
    ((F.assemble_field hx hy u).le.trans (F.lists.visible_le _))

theorem hierarchy_image [StandardBorelSpace X] [Nonempty X]
    {σ : ProbabilityMeasure (Noise d)} {q : Ultrafilter S}
    {π τ : ProbabilityMeasure (Full d (Record X))}
    (hx : ∀ u, Measurable[F.node u] (x u)) (hy : ∀ u, Measurable[F.node u] (y u))
    (hp : MeasurePreserving (F.assemble x y) (F.lists.law (lawSeeds d) q : Measure F.Space)
      (π : Measure (Full d (Record X))))
    (ht : MeasurePreserving (F.assemble x y) (F.lists.law σ q : Measure F.Space)
      (τ : Measure (Full d (Record X))))
    (he : ∀ u A, MeasurableSet[(shape d).field u] A →
      (σ : Measure (Noise d)) A = noise (Node d) A) : Hierarchy π τ := by
  refine Szemeredi.Graph.hierarchy_map hp ht (M := F.node) (F.assemble_field hx hy) F.monotone
    (F.relative q) ?_
  intro u
  have hm : Measurable (fun z => F.assemble x y z u) :=
    (measurable_pi_apply _).comp hp.measurable
  ext B hB
  rw [Measure.map_apply hm hB,Measure.map_apply hm hB]
  exact (F.lists.witness_face (μ := lawSeeds d) (shape d) u σ (he u) q _
    ((F.assemble_field hx hy u).le _ ⟨B,hB,rfl⟩)).symm

end Family
end Szemeredi.Moments.Listing
