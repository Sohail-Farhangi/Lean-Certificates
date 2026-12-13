module

public import Szemeredi.MomentsCommon
public import Szemeredi.MomentsTrace
public import Szemeredi.ArrayCylinder
public import Szemeredi.ArrayDetermined

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace TopologicalSpace
namespace Szemeredi.Moments.Grid
open Szemeredi.Graph (Cell Face FaceAction coordinate field Hierarchy Motion field_le)
open Szemeredi.Seeds (RelativeTo localField le_localField observed observed_pi)
open Szemeredi.Seeds.Grid (Node support cell address origin support_cell cell_address cell_of_le)

variable {d : ℕ} {X S : Type} [mx : MeasurableSpace X] [Semigroup S]
  {ρ ν : ProbabilityMeasure (Cell (Face d) X)} {α β : ProbabilityMeasure (Cell (Node d) X)}
  {D : FaceAction S (Face d) X} {q : Ultrafilter S}
  {Z : Type} [mz : MeasurableSpace Z] {L : Cell (Face d) X → Z}
open Szemeredi.Graph (cylinders cylinders_gen)

attribute [local instance] Ultrafilter.mul


/-! ## Auxiliary information for a finite event on the infinite grid -/

abbrev Off (d : ℕ) := {s : Fin d → ℕ // s ≠ 0}

def punctured (L : Cell (Face d) X → Z) (x : Cell (Node d) X) (s : Off d) :=
  L (view s.val x)

theorem punctured_meas (hl : Measurable L) : Measurable (punctured L) :=
  Measurable.of_eval fun s => hl.comp (view_meas s.val)

theorem finite_event (hl : Measurable L) {T : Set (Off d → Z)} (he : T ∈ cylinders (Off d) Z) :
    ∃ A : Finset (Node d), inside 0 ⊆ (A : Set (Node d)) ∧
      MeasurableSet[field X (A : Set (Node d))] ((punctured L) ⁻¹' T) := by
  obtain ⟨I,E,hE,rfl⟩ := he
  obtain ⟨A,_,ho,hi⟩ := window_exists (fun i : I => i.val.val)
  refine ⟨A,ho,?_⟩
  change MeasurableSet[field X (A : Set (Node d))] {x | ∀ i : I, L (view i.val.val x) ∈ E i}
  let _ : MeasurableSpace (Cell (Node d) X) := field X (A : Set (Node d))
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  change MeasurableSet[_] ((L ∘ view i.val.val) ⁻¹' E i)
  refine (hE i).preimage (hl.comp (measurable_iff_comap_le.mpr ?_))
  rw [← show field X (inside i.val.val) = MeasurableSpace.comap (view i.val.val)
    (inferInstance : MeasurableSpace (Cell (Face d) X)) from field_view X i.val.val]
  exact field_mono (hi i)

variable [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X]
variable (H : GridLaw ρ ν α β) (hr : D.consistent ρ) (hw : D.consistent ν)
  (ht : D.motion.Sends ρ ρ q) (hs : D.motion.Sends ν ρ q)

include H in
theorem GridLaw.joint (D : FaceAction S (Face d) X) (q : Ultrafilter S) :
    MeasurePreserving (fun z => (view 0 z.1,view 0 z.2)) (measureGraph (replicate D) q β)
      (Szemeredi.Graph.limit q (D.motion.graph ν) : Measure (Pair (Face d) X)) :=
  project_whole q H.witness (replicate_act D 0)

include H hw hs in
theorem GridLaw.output :
    MeasurePreserving (view 0 ∘ Prod.snd) (measureGraph (replicate D) q β)
      (ρ : Measure (Cell (Face d) X)) :=
  ((D.proper hw).output hs).comp (H.joint D q)

include H hr hw hs in
set_option maxHeartbeats 1000000 in
theorem GridLaw.auxiliary (hl : Measurable L)
    {T : Set (Off d → Z)} (he : T ∈ cylinders (Off d) Z) :
    Trace.LocalAuxiliary ((view_meas 0).comp measurable_fst) (H.output hw hs)
      ((punctured L ∘ Prod.fst) ⁻¹' T) := by
  obtain ⟨A,ho,he'⟩ := finite_event hl he
  let r := Prod.map (cut (X := X) A) (cut (X := X) A)
  let p : Face d → A := fun i => ⟨cell 0 i, ho (mem_range_self i)⟩
  have hm : MeasurePreserving (fun y => y ∘ p) (trimmed β A : Measure (Cell A X))
      (ν : Measure (Cell (Face d) X)) := by
    have hm : Measurable (fun y : Cell A X => y ∘ p) :=
      Measurable.of_eval fun i => measurable_pi_apply (p i)
    refine ⟨hm,?_⟩
    rw [← (cut_mp β A).map_eq, Measure.map_map hm (cut_meas _)]
    exact H.witness.map_eq
  have hc (s : S) (i : Face d) :
      (limitAction (replicate D) A).act s (p i) = D.act s i := replicate_act D 0 s i
  have hz := cut_graph (D := replicate D) (q := q) (ρ := β) A
  have hd := cut_consistent (H.replicate_consistent hr hw).2 A
  refine ⟨⟨inputs r,inputs_le hz.measurable⟩, ?_, ?_,
    Trace.auxiliary_grid hd hz p hm hc hw hs⟩
  · exact (comap_le_comap_of_eq_comp (fun y => y ∘ p) hm.measurable rfl)
  · rw [field_fullcut] at he'
    exact (show Measurable[inputs r, observed (cut (X := X) A)] Prod.fst from
      measurable_iff_comap_le.mpr (by rw [observed,MeasurableSpace.comap_comp]; exact le_rfl)) he'

end Szemeredi.Moments.Grid
