module
public import Revision.YQEvent

/-! Tests on rectangles separate bounded functions on a product probability space. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Fibres
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Averaging.ZeroMean Averaging.ZeroMean.Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
abbrev fst (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure ν] :=
  B.pull (measurePreserving_fst (μ:=μ) (ν:=ν))
abbrev snd (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :=
  B.pull (measurePreserving_snd (μ:=μ) (ν:=ν))

theorem rect {s : Set Ω} {t : Set Ω'} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    event (μ.prod ν) (hs.prod ht) =
    fst μ ν (event μ hs) * snd μ ν (event ν ht) := by
  apply B.ext
  have h₁ := measurePreserving_fst (μ:=μ) (ν:=ν)
  have h₂ := measurePreserving_snd (μ:=μ) (ν:=ν)
  refine (event_ae _ _).trans (EventuallyEq.trans ?_ (B.mul _ _).symm)
  filter_upwards [(B.pull_ae h₁ _).trans ((event_ae μ hs).comp_tendsto
      h₁.quasiMeasurePreserving.tendsto_ae),
    (B.pull_ae h₂ _).trans ((event_ae ν ht).comp_tendsto h₂.quasiMeasurePreserving.tendsto_ae)]
    with z hz hw
  unfold fst snd
  rw [hz,hw]
  by_cases h : z.1 ∈ s <;> by_cases k : z.2 ∈ t <;> simp [h,k]

open MeasurableSpace in
theorem rect_total (x : B (μ.prod ν)) (h : ∀ y z,
    (B.state (μ.prod ν)).m (fst μ ν y * snd μ ν z * x) = 0) : x = 0 := by
  apply all_events
  have hu : ∫ p, x.rep p ∂μ.prod ν = 0 := by
    have he := h 1 1
    simpa only [map_one,one_mul,B.value] using he
  apply MeasurableSpace.induction_on_inter
    (C:=fun A _ => ∫ p in A, x.rep p ∂μ.prod ν = 0)
    generateFrom_prod.symm isPiSystem_prod
  · simp
  · rintro _ ⟨s,hs,t,ht,rfl⟩
    change MeasurableSet s at hs
    change MeasurableSet t at ht
    rw [← event_int x (hs.prod ht),rect hs ht,h]
  · intro A hA hi
    rw [setIntegral_compl hA x.int,hu,hi,sub_zero]
  intro s hs hm hi
  rw [integral_iUnion hm hs x.int.integrableOn]
  simp [hi]

end Katznelson.Lifting.Fibres
end
