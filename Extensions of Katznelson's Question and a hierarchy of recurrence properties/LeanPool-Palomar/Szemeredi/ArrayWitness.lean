module
public import Szemeredi.ArrayEnlarge

/-! # Preservation of the whole face marginal under enlargement -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped Topology

namespace Szemeredi.Seeds.Lists

variable {I Ω U : Type*} [m₀ : MeasurableSpace Ω] {μ : ProbabilityMeasure Ω}
    (S : Faces (μ : Measure Ω) U) (L : Lists I Ω)

def project (C : Set (Obs I Ω)) (z : L.Space) : (L.tests ∩ C : Set (Obs I Ω)) → Bool :=
  fun i => z ⟨i.val,i.prop.1⟩

theorem continuous_project (C : Set (Obs I Ω)) : Continuous (L.project C) :=
  continuous_pi fun i => continuous_apply (⟨i.val,i.prop.1⟩ : L.tests)

theorem visible_project (C : Set (Obs I Ω)) :
    L.visible C ≤ MeasurableSpace.comap (L.project C) inferInstance := by
  apply generateFrom_le
  rintro _ ⟨a,ha,rfl⟩
  let i : (L.tests ∩ C : Set (Obs I Ω)) := ⟨a,ha⟩
  refine ⟨{z | z i = true}, ?_, ?_⟩
  · exact (show Measurable (fun z : (L.tests ∩ C : Set (Obs I Ω)) → Bool => z i)
      from measurable_pi_apply i) (measurableSet_singleton true)
  · ext z
    change L.project C z i = true ↔ L.coord a z = true
    rw [L.coord_mem ha.1]; rfl

theorem project_meas (u : U) (s : I) :
    Measurable[S.field u] (L.project (S.observations u) ∘ L.encode s) := by
  have h : ∀ i : (L.tests ∩ S.observations u : Set (Obs I Ω)),
      Measurable[S.field u] (readBit s i.val) :=
    fun i => S.measurable_readBit_node i.prop.2 s
  let _ : MeasurableSpace Ω := S.field u
  exact Measurable.of_eval h

/-- Masking out every coordinate outside a chosen face gives identical
distributions under the witness law and the reference law. -/
theorem witness_map (u : U) (ν : ProbabilityMeasure Ω)
    (hν : ∀ D, MeasurableSet[S.field u] D → (ν : Measure Ω) D = (μ : Measure Ω) D)
    (p : Ultrafilter I) :
    (L.law ν p).map (L.project (S.observations u)) =
      (L.law μ p).map (L.project (S.observations u)) := by
  let C := S.observations (I := I) u
  have hy : Countable (L.tests ∩ C : Set (Obs I Ω)) :=
    (L.countable.mono inter_subset_left).to_subtype
  have hm := (L.continuous_project C).measurable
  have hc := ProbabilityMeasure.continuous_map (L.continuous_project C)
  have he : ∀ s, (ν.map (L.encode s)).map (L.project C) =
      (μ.map (L.encode s)).map (L.project C) := by
    intro s
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map hm (L.measurable_encode s)]
    ext D hD
    rw [Measure.map_apply (hm.comp (L.measurable_encode s)) hD,
      Measure.map_apply (hm.comp (L.measurable_encode s)) hD]
    exact hν _ (L.project_meas S u s hD)
  refine tendsto_nhds_unique (hc.continuousAt.tendsto.comp (L.law_tendsto ν p)) ?_
  exact (hc.continuousAt.tendsto.comp (L.law_tendsto μ p)).congr'
    (Eventually.of_forall fun s => (he s).symm)

theorem witness_face (u : U) (ν : ProbabilityMeasure Ω)
    (hν : ∀ D, MeasurableSet[S.field u] D → (ν : Measure Ω) D = (μ : Measure Ω) D)
    (p : Ultrafilter I) (A : Set L.Space) (hA : MeasurableSet[L.node S u] A) :
    (L.law ν p : Measure L.Space) A = (L.law μ p : Measure L.Space) A := by
  let C := S.observations (I := I) u
  have hy : Countable (L.tests ∩ C : Set (Obs I Ω)) :=
    (L.countable.mono inter_subset_left).to_subtype
  obtain ⟨D,hD,rfl⟩ := measurableSet_comap.mp (L.visible_project C _ hA)
  have hm := (L.continuous_project C).measurable
  rw [← (L.law ν p).map_apply' hm.aemeasurable hD, ← (L.law μ p).map_apply' hm.aemeasurable hD,
    L.witness_map S u ν hν p]

end Szemeredi.Seeds.Lists
