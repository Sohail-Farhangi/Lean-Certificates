module
public import Szemeredi.GraphTerminal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

open Seeds
namespace Diagram
variable {J Y : Type} [MeasurableSpace Y]

theorem seeds [PartialOrder J] [Fintype J]
    {k : ℕ} {ν : ProbabilityMeasure (ShiftSpace k)} {p : Ultrafilter Gamma}
    {T : Diagram J Y (Fin (k+1)) (ShiftSpace k)}
    {V : Motions Gamma (Fin (k+1)) (ShiftSpace k)}
    (h : ShiftInvariant ν) (H : T.Diagonal ν) (hs : Realization T.ref T.wit)
    (hv : ∀ i g, V.move i g = symShift (prefixMap i g))
    (hn : ((T.present V).admissible p).Nonempty) :
    SeedModel ν p := by
  obtain ⟨Ω,m₀,m,α,β,f,hm,hc,hi,he,hf,hα,hβ⟩ := hs
  refine ⟨Ω,m₀,J,inferInstance,m,α,β,fun i => Iic (T.face i),T.rows ∘ f,
    hm,hc,hi,fun i => he _,fun i => (T.meas i).comp (hf _),?_,?_⟩
  · rw [← final_law h H hv hn]
    apply ProbabilityMeasure.toMeasure_injective
    change (α : Measure Ω).map (T.rows ∘ f) = (T.ref : Measure _).map T.rows
    rw [← Measure.map_map T.rows_meas hα.measurable,hα.map_eq]
  · apply ProbabilityMeasure.toMeasure_injective
    change (β : Measure Ω).map (T.rows ∘ f) = (ν : Measure _).map (diagonal k)
    rw [← Measure.map_map T.rows_meas hβ.measurable,hβ.map_eq,← H.mp.map_eq,
      Measure.map_map (continuous_diagonal k).measurable H.mp.measurable]
    exact Measure.map_congr (H.equal.mono fun z hz => funext hz)

end Diagram
end Szemeredi.Graph
