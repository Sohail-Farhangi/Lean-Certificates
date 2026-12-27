module
public import Revision.RSection

/-! Version for almost-everywhere lifts. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Reduction
open TopologicalSpace
variable {X Y Z : Type} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace Z]

variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]

theorem lift_ae {f : X → Y} (hf : Continuous f) {g : Z → Y} (hg : Measurable g)
    {μ : Measure Z} (he : ∀ᵐ z ∂μ, g z ∈ Set.range f) :
    ∃ b : Z → X, Measurable b ∧ ∀ᵐ z ∂μ, f (b z) = g z := by
  classical
  obtain ⟨x⟩ := ‹Nonempty X›
  let S := g ⁻¹' Set.range f
  have hs : MeasurableSet S := hg (isCompact_range hf).isClosed.measurableSet
  let u := S.piecewise g (fun _ => f x)
  have hu : Measurable u := hg.piecewise hs measurable_const
  have h (z : Z) : u z ∈ Set.range f := by
    by_cases hz : z ∈ S
    · simp only [u,Set.piecewise,hz,ite_true]
      exact hz
    · simp only [u,Set.piecewise,hz,ite_false]
      exact Set.mem_range_self _
  obtain ⟨b,hb,ht⟩ := lift hf hu h
  refine ⟨b,hb,?_⟩
  filter_upwards [he] with z hz
  rw [ht]
  exact ite_eq_left (show z ∈ S from hz)

end Reduction

end Katznelson.Lifting
end
