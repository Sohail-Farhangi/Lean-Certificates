module
public import Szemeredi.GraphFaces

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Functoriality of replicated graph laws -/

variable {M X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace X] [BorelSpace X] [MetrizableSpace X] [SecondCountableTopology X]
  [CompactSpace X] [TopologicalSpace Y] [BorelSpace Y] [MetrizableSpace Y]
  [SecondCountableTopology Y] [CompactSpace Y]

omit [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem limit_map {μ : M → ProbabilityMeasure X} {ν : M → ProbabilityMeasure Y}
    {f : X → Y} (p : Ultrafilter M) (hf : Continuous f)
    (hm : ∀ s, MeasurePreserving f (μ s : Measure X) (ν s : Measure Y)) :
    MeasurePreserving f (limit p μ : Measure X) (limit p ν : Measure Y) := by
  have ht := (ProbabilityMeasure.continuous_map hf).continuousAt.tendsto.comp (limit_tendsto p μ)
  have he : (limit p μ).map f = limit p ν := tendsto_nhds_unique ht (by
    change Tendsto (fun i => (μ i).map f) _ _
    rw [show (fun i => (μ i).map f) = ν from funext fun i =>
      ProbabilityMeasure.toMeasure_injective (hm i).map_eq]
    exact limit_tendsto p ν)
  exact ⟨hf.measurable,congrArg ProbabilityMeasure.toMeasure he⟩

variable [Semigroup M]

theorem Motion.project {D : Motion M X} {E : Motion M Y}
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} {f : X → Y}
    (p : Ultrafilter M) (hf : Continuous f)
    (hm : MeasurePreserving f (μ : Measure X) (ν : Measure Y))
    (hc : ∀ s x, f (D.act s x) = E.act s (f x)) :
    MeasurePreserving (Prod.map f f) (limit p (D.graph μ) : Measure (X × X))
      (limit p (E.graph ν) : Measure (Y × Y)) := by
  have ht := hf.prodMap hf
  apply limit_map p ht
  intro s
  refine ⟨ht.measurable,?_⟩
  rw [← (D.mp μ s).map_eq,Measure.map_map ht.measurable (D.mp μ s).measurable,
    ← (E.mp ν s).map_eq,← hm.map_eq,Measure.map_map (E.mp ν s).measurable hm.measurable]
  congr 1
  funext x
  simp only [Function.comp_apply,Prod.map_apply,hc]

variable {J K : Type*} [Fintype J] [Fintype K]

theorem FaceAction.project {D : FaceAction M K Y} {E : FaceAction M J Y}
    {μ : ProbabilityMeasure (Cell K Y)} {ν : ProbabilityMeasure (Cell J Y)}
    (p : Ultrafilter M) (π : J → K)
    (hm : MeasurePreserving (fun z => z ∘ π) (μ : Measure (Cell K Y)) (ν : Measure (Cell J Y)))
    (hc : ∀ s j, D.act s (π j) = E.act s j) :
    MeasurePreserving (fun z => (z.1 ∘ π,z.2 ∘ π))
      (limit p (D.motion.graph μ) : Measure (Cell K Y × Cell K Y))
      (limit p (E.motion.graph ν) : Measure (Cell J Y × Cell J Y)) := by
  refine Motion.project (D := D.motion) (E := E.motion) p
    (continuous_pi fun i => continuous_apply (π i)) hm ?_
  intro s x
  funext j
  exact congrFun (hc s j) _

end Szemeredi.Graph
