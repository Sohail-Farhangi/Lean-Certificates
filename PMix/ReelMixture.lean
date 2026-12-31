module

public import PMix.ReelPin

/-! # Invariance of a mixture under a fiberwise map -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory


namespace Reel
open PMix.Sectors
variable {Y : Type*} [MeasurableSpace Y] {A : U.Admitted ω D δ} (B : Reel A Y)

theorem preserve_mix {X : Type*} [MeasurableSpace X] {κ : Kernel Y X} {m : Measure Y}
    {f : X → X} {S : Y → Y} (hf : Measurable f) (hs : MeasurePreserving S m m)
    (h : ∀ᵐ y ∂m, MeasurePreserving f (κ y) (κ (S y))) :
    MeasurePreserving f (κ ∘ₘ m) (κ ∘ₘ m) := by
  refine ⟨hf,?_⟩
  ext E he
  rw [Measure.map_apply hf he,Measure.bind_apply (hf he) κ.aemeasurable,
    Measure.bind_apply he κ.aemeasurable]
  calc
    _ = ∫⁻ y, κ (S y) E ∂m := by
      apply lintegral_congr_ae
      filter_upwards [h] with y hy
      exact hy.measure_preimage he.nullMeasurableSet
    _ = ∫⁻ y, κ y E ∂m := by
      rw [← lintegral_map (Kernel.measurable_coe κ he) hs.measurable,hs.map_eq]

end Reel
end PMix.Reversal.Atlas
