module

public import Szemeredi.ArrayShape
public import Szemeredi.GraphTransport

/-! # Marked cylinder limits with a moving witness law -/
@[expose] public section
noncomputable section
open Set MeasureTheory MeasurableSpace Filter Szemeredi.Seeds Szemeredi.Seeds.Table
open scoped Topology
namespace Szemeredi.Seeds.Lists

variable {I Ω : Type} [MeasurableSpace Ω] (L : Lists I Ω) (C : Set (Obs I Ω))

/-- Keep the observations at this face and pad the other coordinates with zero. -/
def pad (z : L.Space) (a : L.tests) : Bool := by
  classical
  exact if a.val ∈ C then z a else false

theorem continuous_pad : Continuous (L.pad C) := by
  apply continuous_pi
  intro a
  by_cases h : a.val ∈ C
  · simp only [pad,ite_eq_left h]
    exact continuous_apply _
  simp only [pad,ite_eq_right h]
  exact continuous_const

theorem pad_event {a : Obs I Ω} (ha : a ∈ L.tests ∩ C) :
    L.pad C ⁻¹' (event L.coord a) = event L.coord a := by
  ext z
  simp only [event,mem_preimage,mem_ofPred_eq,L.coord_mem ha.1,pad,ite_eq_left ha.2]

theorem comap_pad :
    (inferInstance : MeasurableSpace L.Space).comap (L.pad C) = L.visible C := by
  refine le_antisymm ?_ (generateFrom_le ?_)
  · let _ := L.visible C
    apply measurable_iff_comap_le.mp
    apply Measurable.of_eval
    intro a
    apply measurable_to_bool
    by_cases h : a.val ∈ C
    · have he : (fun z => L.pad C z a) ⁻¹' {true} = event L.coord a.val := by
        ext z
        simp [pad,h,event,L.coord_mem a.prop]
      rw [he]
      exact event_meas L.coord ⟨a.prop,h⟩
    have he : (fun z => L.pad C z a) ⁻¹' {true} = ∅ := by ext z; simp [pad,h]
    rw [he]
    exact .empty
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨event L.coord a,L.measurable_coord a (measurableSet_singleton _),L.pad_event C ha⟩

def movingLaw (ν : I → ProbabilityMeasure Ω) (p : Ultrafilter I) : ProbabilityMeasure L.Space :=
  Graph.limit p (fun s => (ν s).map (L.encode s))

theorem movingLaw_tendsto (ν : I → ProbabilityMeasure Ω) (p : Ultrafilter I) :
    Tendsto (fun s => (ν s).map (L.encode s)) (p : Filter I) (𝓝 (L.movingLaw ν p)) :=
  Graph.limit_tendsto _ _

theorem moving_clopen_tendsto (ν : I → ProbabilityMeasure Ω) (p : Ultrafilter I)
    {E : Set L.Space} (he : IsClopen E) :
    Tendsto (fun s => (ν s : Measure Ω).real (L.encode s ⁻¹' E)) (p : Filter I)
      (𝓝 ((L.movingLaw ν p : Measure L.Space).real E)) := by
  apply (Graph.clopen_tendsto (L.movingLaw_tendsto ν p) he).congr'
  exact Eventually.of_forall fun s => congrArg ENNReal.toReal
    ((ν s).map_apply' (L.measurable_encode s).aemeasurable he.isOpen.measurableSet)

variable {U : Type} {μ : ProbabilityMeasure Ω} (S : Faces (μ : Measure Ω) U)

theorem moving_pad_agree (ν : I → ProbabilityMeasure Ω) (p : Ultrafilter I) (u : U)
    (hν : ∀ s D, MeasurableSet[S.field u] D → (ν s : Measure Ω) D = (μ : Measure Ω) D) :
    (L.law μ p : Measure L.Space).map (L.pad (S.observations u)) =
      (L.movingLaw ν p : Measure L.Space).map (L.pad (S.observations u)) := by
  let C := S.observations (I := I) u
  have hm := (L.continuous_pad C).measurable
  have hc := ProbabilityMeasure.continuous_map (L.continuous_pad C)
  have he : ∀ s, (μ.map (L.encode s)).map (L.pad C) =
      ((ν s).map (L.encode s)).map (L.pad C) := by
    intro s
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map hm (L.measurable_encode s)]
    ext D hD
    rw [Measure.map_apply (hm.comp (L.measurable_encode s)) hD,
      Measure.map_apply (hm.comp (L.measurable_encode s)) hD]
    have hv : MeasurableSet[L.visible C] (L.pad C ⁻¹' D) := by
      rw [← L.comap_pad]
      exact ⟨D,hD,rfl⟩
    obtain ⟨P,hP,he⟩ := measurableSet_comap.mp (L.visible_project C _ hv)
    apply Eq.symm
    apply hν
    rw [preimage_comp,← he]
    exact L.project_meas S u s hP
  have hh : (L.law μ p).map (L.pad C) = (L.movingLaw ν p).map (L.pad C) :=
    tendsto_nhds_unique (hc.continuousAt.tendsto.comp (L.law_tendsto μ p))
      ((hc.continuousAt.tendsto.comp (L.movingLaw_tendsto ν p)).congr'
        (Eventually.of_forall fun s => (he s).symm))
  exact congrArg (fun ρ : ProbabilityMeasure L.Space => (ρ : Measure L.Space)) hh

end Szemeredi.Seeds.Lists
