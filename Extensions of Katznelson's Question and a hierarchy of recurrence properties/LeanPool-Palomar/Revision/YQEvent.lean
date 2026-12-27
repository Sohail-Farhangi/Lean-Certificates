module
public import Revision.ZMBases
public import Revision.ZMMap

/-! Events as elements of the real algebra and uniqueness from testing their integrals. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Fibres
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Averaging.ZeroMean Averaging.ZeroMean.Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
def event (μ : Measure Ω) {s : Set Ω} (hs : MeasurableSet s) : B μ :=
  B.make μ (s.indicator fun _ => (1:ℝ)) (measurable_const.indicator hs)
    ⟨1,by intro z; by_cases h : z ∈ s <;> simp [h]⟩

theorem event_ae (μ : Measure Ω) {s : Set Ω} (hs : MeasurableSet s) :
    (event μ hs).rep =ᵐ[μ] s.indicator (fun _ => (1:ℝ)) := B.make_rep

variable [IsProbabilityMeasure μ]

theorem event_int (x : B μ) {s : Set Ω} (hs : MeasurableSet s) :
    (B.state μ).m (event μ hs * x) = ∫ z in s, x.rep z ∂μ := by
  rw [B.value,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [B.mul (event μ hs) x,event_ae μ hs] with z hz he
  rw [hz,he]
  by_cases h : z ∈ s <;> simp [h]

theorem all_events (x : B μ) (h : ∀ s, MeasurableSet s → ∫ z in s, x.rep z ∂μ = 0) :
    x = 0 := by
  apply B.ext
  refine EventuallyEq.trans ?_ (B.zero μ).symm
  apply ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => x.int.integrableOn)
  exact fun s hs _ => h s hs

end Katznelson.Lifting.Fibres
end
