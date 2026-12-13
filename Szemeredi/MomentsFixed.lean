module
public import Szemeredi.MomentsRecording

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
open Szemeredi.Seeds.Grid (roll_local roll_meas roll_equivariant gridRef_mp)
open Szemeredi.Graph (comap_field coord_le relative_map)



/-! ## Measurable readings retained by fixed one-coordinate marginals -/

open Szemeredi.Graph (limit limit_fixed limit_map)

variable {Y Ω : Type} [MeasurableSpace Ω]
  [MeasurableSpace X] [TopologicalSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X] [CompactSpace X]
  [MeasurableSpace Y] [TopologicalSpace Y] [MetrizableSpace Y]
  [SecondCountableTopology Y] [BorelSpace Y] [CompactSpace Y]

omit [TopologicalSpace X] [MetrizableSpace X] [SecondCountableTopology X] [BorelSpace X]
    [CompactSpace X] [TopologicalSpace Y] [MetrizableSpace Y] [SecondCountableTopology Y]
    [BorelSpace Y] [CompactSpace Y] in
theorem pushed {a : Ω → X} {f : X → Y} {μ : ProbabilityMeasure Ω}
    {ν : Measure Y} (ha : Measurable a) (hf : Measurable f)
    (h : MeasurePreserving (f ∘ a) (μ : Measure Ω) ν) :
    MeasurePreserving f (μ.map a : Measure X) ν :=
  ⟨hf,(Measure.map_map hf ha).trans h.map_eq⟩

omit [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem compare_readings (q : Ultrafilter S) (μ : ProbabilityMeasure Ω)
    {a : S → Ω → X} {b : S → Ω → Y} {f : X → Y}
    (ha : ∀ s, Measurable (a s)) (hf : Continuous f) (he : ∀ s, f ∘ a s = b s) :
    MeasurePreserving f (limit q (fun s => μ.map (a s)) : Measure X)
      (limit q (fun s => μ.map (b s)) : Measure Y) := by
  apply limit_map q hf
  intro s
  refine ⟨hf.measurable,?_⟩
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map hf.measurable (ha s),he s]

omit [SecondCountableTopology X] [SecondCountableTopology Y] [CompactSpace Y] in
theorem kept_reading (q : Ultrafilter S) (μ : ProbabilityMeasure Ω)
    {a : S → Ω → X} {ν : ProbabilityMeasure Y}
    {f : X → Y} {g : X → (ℕ → Bool)} {r : Y → (ℕ → Bool)}
    (ha : ∀ s, Measurable (a s)) (hf : Continuous f) (hg : Continuous g)
    (hr : Measurable r)
    (hp : ∀ s, MeasurePreserving (f ∘ a s) (μ : Measure Ω) (ν : Measure Y))
    (he : ∀ s x, g (a s x) = r (f (a s x))) :
    ∀ᵐ z ∂(limit q (fun s => μ.map (a s)) : Measure X), g z = r (f z) := by
  let F := fun x => (x,r x)
  have hm : Measurable F := measurable_id.prodMk hr
  have ht : ∀ s, MeasurePreserving (fun z => (f z,g z)) (μ.map (a s) : Measure X)
      (ν.map F : Measure (Y × (ℕ → Bool))) := by
    intro s
    apply pushed (ha s) (hf.prodMk hg).measurable
    have he' : (fun z => (f z,g z)) ∘ a s = F ∘ f ∘ a s :=
      funext fun x => Prod.ext rfl (he s x)
    rw [he']
    exact (show MeasurePreserving F (ν : Measure Y) (ν.map F : Measure _) from
      ⟨hm,rfl⟩).comp (hp s)
  have hv := limit_fixed q (hf.prodMk hg) ht
  refine hv.quasiMeasurePreserving.ae (p := fun z => z.2 = r z.1) ?_
  rw [ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff hm.aemeasurable
    (measurableSet_eq_fun measurable_snd (hr.comp measurable_fst))).mpr
    (Eventually.of_forall fun _ => rfl)

end Szemeredi.Moments.Listing
