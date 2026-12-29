module
public import Covers.Area
public import Covers.Preserving

/-! Null fibers along a continuous measure-preserving circle of transformations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]

theorem swept (μ : Measure X) [IsFiniteMeasure μ] (f : X → Torus → X)
    (h : Continuous (uncurry f)) (he : ∀ s, MeasurePreserving (fun x => f x s) μ μ)
    {b : Set X} (hb : MeasurableSet b) (hf : ∀ x, (f x ⁻¹' b).Finite) : μ b = 0 := by
  let _ : NullSingletonClass (volume : Measure Torus) := ⟨fun x => by
    rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]
    simp⟩
  have hm := hb.preimage h.measurable
  have hh : (μ.prod (volume : Measure Torus)) (uncurry f ⁻¹' b) = 0 :=
    (Measure.measure_prod_null hm).mpr (ae_of_all _ fun x => (hf x).measure_zero _)

  have hs : ((volume : Measure Torus).prod μ) (Prod.swap ⁻¹' (uncurry f ⁻¹' b)) = 0 := by
    rw [← Measure.map_apply measurable_swap hm,Measure.prod_swap,hh]
  obtain ⟨s,hs⟩ := (Measure.measure_prod_null (hm.preimage measurable_swap) |>.mp hs).exists
  exact ((he s).measure_preimage hb.nullMeasurableSet).symm.trans hs

end Katznelson.Eleven
end
