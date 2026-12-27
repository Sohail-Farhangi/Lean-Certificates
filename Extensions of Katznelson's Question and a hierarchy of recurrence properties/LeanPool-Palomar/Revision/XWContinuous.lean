module
public import Revision.XWPure

/-! Integration against a fixed pushforward is continuous on the uniform space of continuous functions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : System X} {r : ℤ}

variable {Y : Type} [TopologicalSpace Y]

theorem cont_avg (μ : Measure X) [IsProbabilityMeasure μ] (P : C(X,Y)) :
    Continuous (fun f : C(Y,ℂ) => ∫ x, f (P x) ∂μ) := by
  let g (f : C(Y,ℂ)) := ContinuousMap.toLp 1 μ ℂ (f.comp P)
  have h : Continuous g := (ContinuousMap.toLp 1 μ ℂ).continuous.comp
    (ContinuousMap.continuous_precomp P)
  apply (continuous_integral.comp h).congr
  exact fun f => integral_congr_ae (ContinuousMap.coeFn_toLp (p:=1) (𝕜:=ℂ) μ (f.comp P))


end Katznelson.Lifting.Averaging.Phase
end
