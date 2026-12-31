module

public import PMix.VariationDensity

/-! # Uniform set bounds for a translated density -/
@[expose] public section
noncomputable section
namespace PMix.Variation
open Set Filter MeasureTheory
open scoped Topology ENNReal

variable {X : Type*} [MeasurableSpace X] {m ν : Measure X}

variable [IsFiniteMeasure ν] [SigmaFinite m]

theorem preimage_bound (h : ν ≪ m) {f : X → X} (hf : MeasurePreserving f m m)
    {s : Set X} (hs : MeasurableSet s) :
    |ν.real (f ⁻¹' s) - ν.real s| ≤
      dist (density ν m) (Lp.compMeasurePreserving f hf (density ν m)) := by
  have hmap : AEStronglyMeasurable (density ν m) (m.map f) := by
    rw [hf.map_eq]
    exact Lp.aestronglyMeasurable _
  have hi := setIntegral_map hs hmap hf.measurable.aemeasurable
  rw [hf.map_eq,density_set h] at hi
  have hh := uniform_set (density ν m) (Lp.compMeasurePreserving f hf (density ν m)) (f ⁻¹' s)
  rw [density_set h,integral_congr_ae (ae_restrict_of_ae
    (Lp.coeFn_compMeasurePreserving (density ν m) hf))] at hh
  rw [hi]
  exact hh

end PMix.Variation
