module

public import Szemeredi.MomentsRect
public import Szemeredi.MomentsApprox

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments

variable {Ω X : Type*} {Y L K : MeasurableSpace Ω} {m C : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {x : Ω → X}


variable {S : Type*} {y : Ω → X}
  {R : S → X → X} {q : Ultrafilter S}

variable {hx : MeasurePreserving x μ ν} {hy : MeasurePreserving y μ ν}
  {hR : ∀ s, MeasurePreserving (R s) ν ν} {hY : Y ≤ mo} {hL : L ≤ mo}
  {hK : K ≤ mo} (G : Graph hx hy hR q hY hL hK)

/-- Density of the output rectangles in the actual joint output law.
No absolute continuity with respect to a product law is required. -/
theorem Graph.approx_of_generator [IsProbabilityMeasure μ]
    {W : Type*} [mw : MeasurableSpace W] {F : Ω → W}
    (hF : Measurable F) {C : Set (Set W)} (hg : Szemeredi.Graph.Generator C)
    (hbox : ∀ A, ∀ hA : A ∈ C,
      G.OutputApprox (ind μ ((hg.meas hA).preimage hF) 1))
    {a : H μ} (ha : AEStronglyMeasurable[mw.comap F] a μ) : G.OutputApprox a := by
  let law : ProbabilityMeasure W := ⟨μ.map F, inferInstance⟩
  have hp : MeasurePreserving F μ (law : Measure W) := ⟨hF, rfl⟩
  obtain ⟨g, rfl⟩ := pull_exists hp ha
  refine hg.induct law (P := fun u => G.OutputApprox (pull hp u)) ?_ ?_ ?_ ?_ g
  · intro A hA
    have he : pull hp (Szemeredi.Graph.mark law (hg.meas hA)) =
        ind μ ((hg.meas hA).preimage hF) 1 := pull_ind (hx := hp) (hg.meas hA)
    rw [he]
    exact hbox A hA
  · intro u v hu hv
    rw [map_add]
    exact G.approx_add hu hv
  · intro c u hu
    rw [map_smul]
    exact G.approx_smul c hu
  · exact G.approx_closed.preimage (pull hp).continuous

end Szemeredi.Moments
