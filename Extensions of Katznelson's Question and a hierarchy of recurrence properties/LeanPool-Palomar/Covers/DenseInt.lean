module
public import Covers.Daily

/-! Determination of a law by countably many ambient moments. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Refreshing
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Stages Spin Finset

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y]
  [MetrizableSpace X] [MetrizableSpace Y] [MeasurableSpace X] [BorelSpace X]

theorem determined {μ ν : ProbabilityMeasure X} {k : X → Y} (hc : Continuous k) (hi : Injective k)
    (h : ∀ j : ℕ, (∫ x, denseSeq C(Y,ℝ) j (k x) ∂(μ:Measure X)) =
      ∫ x, denseSeq C(Y,ℝ) j (k x) ∂(ν:Measure X)) : μ = ν := by
  let _ : MeasurableSpace Y := borel _
  let _ : BorelSpace Y := ⟨rfl⟩
  have he : MeasurableEmbedding k := (hc.isClosedEmbedding hi).measurableEmbedding
  have ha (f : C(Y,ℝ)) : (∫ x, f (k x) ∂(μ:Measure X)) = ∫ x, f (k x) ∂(ν:Measure X) :=
    congrFun ((denseRange_denseSeq C(Y,ℝ)).equalizer
      ((int_cont μ).comp (ContinuousMap.continuous_precomp (⟨k,hc⟩ : C(X,Y))))
      ((int_cont ν).comp (ContinuousMap.continuous_precomp (⟨k,hc⟩ : C(X,Y)))) (funext h)) f
  apply ProbabilityMeasure.toMeasure_injective
  apply he.map_injective
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  change (∫ x, f.toContinuousMap x ∂(Measure.map k (μ:Measure X))) =
    ∫ x, f.toContinuousMap x ∂(Measure.map k (ν:Measure X))
  rw [integral_map he.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map he.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact ha f.toContinuousMap

end Katznelson.Eleven.Refreshing
end
