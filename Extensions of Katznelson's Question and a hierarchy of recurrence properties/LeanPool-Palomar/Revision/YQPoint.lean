module
public import Revision.YQDual
public import Revision.YQEvent

/-! The initial one-point algebra; and naturality of event indicators. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Fibres
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Averaging.ZeroMean Averaging.ZeroMean.Realized
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : Acts (B μ)} {A : Base (B.state μ)} {Y Z : Process}
theorem Port.point (p : Port H Y) (h : Subsingleton Y.Y) : p.Inside A := by
  obtain ⟨z,_⟩ := (ae_of_all Y.μ (fun _ => trivial)).exists
  intro y
  have he : y = algebraMap ℝ (B Y.μ) (y.rep z) := by
    apply B.ext
    exact EventuallyEq.trans (Eventually.of_forall (fun a => congrArg y.rep (h.elim a z))) (B.const _ _).symm
  rw [he,AlgHom.commutes]
  exact A.S.algebraMap_mem _

variable {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'}
omit [IsProbabilityMeasure μ] in
theorem pull_event {f : Ω → Ω'} (hf : MeasurePreserving f μ ν) {s : Set Ω'} (hs : MeasurableSet s) :
    B.pull hf (event ν hs) = event μ (hf.measurable hs) := by
  apply B.ext
  refine (B.pull_ae _ _).trans (((event_ae _ hs).comp_tendsto hf.quasiMeasurePreserving.tendsto_ae).trans
    (EventuallyEq.trans ?_ (event_ae _ _).symm))
  exact Eventually.of_forall (fun a => by by_cases h : f a ∈ s <;> simp [h])

end Katznelson.Lifting.Fibres
end
