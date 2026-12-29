module
public import Katznelson.Coding
public import Covers.Preserving

/-! Pushing laws through equivariant maps without assuming surjectivity. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {T : System X} {V : System Y} {μ : ProbabilityMeasure X}
  {f : X → Y}

theorem mapped (hf : Continuous f) (he : ∀ i x, f (T i x) = V i (f x))
    (h : T.InvariantLaw μ) : V.InvariantLaw (μ.map f) := by
  intro i
  refine ⟨(V.cont i).measurable,?_⟩
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_map (V.cont i).measurable hf.measurable,
    show V i ∘ f = f ∘ T i from (funext (he _)).symm,
    ← Measure.map_map hf.measurable (T.cont _).measurable,(h i).map_eq]

theorem projected (hf : Continuous f) (he : ∀ i x, f (T i x) = V i (f x))
    (h : T.ErgodicLaw μ) : V.ErgodicLaw (μ.map f) := by
  have h' : MeasurePreserving f (μ : Measure X) (μ.map f) := ⟨hf.measurable,rfl⟩
  exact System.ergodic_iff.mpr
    (h'.ergodic_of_ergodic_semiconj h.generator (V.cont _).measurable (he 1))

end Katznelson.Eleven
end
