module
public import Szemeredi.ArrayListing

/-! # Marginals of the input and output experiments -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace TopologicalSpace
open scoped Classical

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy)
open Graph.Hierarchy (Keys)

variable {d : ℕ} {X M : Type} [MeasurableSpace X] [MeasurableSpace M]
  {ρ ω : ProbabilityMeasure (Cell (Face d) X)} (K : Keys ρ)
  {o : M → X} {ξ : ProbabilityMeasure (Cell (Face d) M)}

theorem visibleLaw_origin [StandardBorelSpace X] (ξ : ProbabilityMeasure (Cell (Face d) M))
    (ho : Measurable o) : ∀ᵐ z ∂visibleLaw K o ξ, z.1 ∘ cell 0 = each o z.2 := by
  have hp := scene_mp K ξ ho
  rw [← hp.map_eq]
  apply (ae_map_iff hp.measurable.aemeasurable (measurableSet_eq_fun
    (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst)
    ((each_meas ho).comp measurable_snd))).mpr
  exact Eventually.of_forall fun z => refresh_origin K (each o z.1,z.2)

theorem visibleLaw_reference [MeasurableEq X] (h : Hierarchy ρ ω)
    (ha : MeasurePreserving (each o) (ξ : Measure (Cell (Face d) M))
      (ρ : Measure (Cell (Face d) X))) (ho : Measurable o) :
    MeasurePreserving Prod.fst (visibleLaw K o ξ) (gridRef K : Measure (Full d X)) := by
  have hh : Hierarchy ρ ρ := by
    refine ⟨h.relative,?_,fun _ => rfl⟩
    intro i j hj
    obtain ⟨f,hf,he,_⟩ := h.restrict i j hj
    exact ⟨f,hf,he,he⟩
  rw [← gridRef_eq K h]
  exact visibleLaw_grid K hh ha ho

end Szemeredi.Seeds.Grid

namespace Szemeredi.Moments.Listing

open Szemeredi.Graph (Face Cell Hierarchy FaceAction)
open Szemeredi.Graph.Hierarchy (Keys)
open Szemeredi.Seeds.Grid (each Full gridRef gridWit visibleLaw visibleLaw_grid visibleLaw_reference)

variable {d : ℕ} {X S : Type} [MeasurableSpace X] [Semigroup S]
  {ρ ν : ProbabilityMeasure (Cell (Face d) X)} (K : Keys ρ) (D : FaceAction S (Face d) X)
  (F : Family d S) (q : Ultrafilter S)
  [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X] [StandardBorelSpace X]

theorem center_outputs (h : Hierarchy ρ ν) (hr : D.consistent ρ) (hw : D.consistent ν)
    (ht : D.motion.Sends ρ ρ q) (ht' : D.motion.Sends ν ρ q) :
    MeasurePreserving (each after)
      (originLaw (reference K D F q) : Measure (Cell (Face d) (Record X)))
      (ρ : Measure (Cell (Face d) X)) ∧
    MeasurePreserving (each after)
      (originLaw (witness K D F q ν) : Measure (Cell (Face d) (Record X)))
      (ρ : Measure (Cell (Face d) X)) := by
  obtain ⟨hr',hw'⟩ := center_graphs K D F q h
  exact ⟨((D.proper hr).output ht).comp hr',((D.proper hw).output ht').comp hw'⟩

theorem input_grids (h : Hierarchy ρ ν) :
    MeasurePreserving Prod.fst (visibleLaw K before (originLaw (reference K D F q)))
      (gridRef K : Measure (Full d X)) ∧
    MeasurePreserving Prod.fst (visibleLaw K before (originLaw (witness K D F q ν)))
      (gridWit K ν : Measure (Full d X)) := by
  obtain ⟨hr,hw⟩ := center_inputs K D F q h
  exact ⟨visibleLaw_reference K h hr before_meas,visibleLaw_grid K h hw before_meas⟩

theorem output_grids (h : Hierarchy ρ ν) (hr : D.consistent ρ) (hw : D.consistent ν)
    (ht : D.motion.Sends ρ ρ q) (ht' : D.motion.Sends ν ρ q) :
    MeasurePreserving Prod.fst (visibleLaw K after (originLaw (reference K D F q)))
      (gridRef K : Measure (Full d X)) ∧
    MeasurePreserving Prod.fst (visibleLaw K after (originLaw (witness K D F q ν)))
      (gridRef K : Measure (Full d X)) := by
  obtain ⟨hr',hw'⟩ := center_outputs K D F q h hr hw ht ht'
  exact ⟨visibleLaw_reference K h hr' after_meas,visibleLaw_reference K h hw' after_meas⟩

end Szemeredi.Moments.Listing
