module

public import PMix.WeakDouble

/-! # A criterion for simultaneous invariance from the two marginals -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PMix.Weak

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f : ℕ → X → Y} {g : X → Y}

variable [MeasurableSpace X] [BorelSpace X] [FirstCountableTopology X]
    [SecondCountableTopology X] [HasOuterApproxClosed (X × X)]
    {M : ℕ → ProbabilityMeasure (X × X)} {m : ProbabilityMeasure (X × X)}
    {T : ℕ → X → X} {S : X → X} {ν : Measure X}

theorem both (ht : Tendsto M atTop (𝓝 m))
    (hf : ∀ j, MeasurePreserving (Prod.map (T j) (T j)) (M j) (M j)) (hg : Measurable S)
    (h : ∀ᵐ x ∂ν, Approaches T S x)
    (hu : MeasurePreserving Prod.fst (m : Measure (X × X)) ν)
    (hv : MeasurePreserving Prod.snd (m : Measure (X × X)) ν) :
    MeasurePreserving (Prod.map S S) m m := by
  refine invariant ht hf (hg.prodMap hg) ?_
  filter_upwards [hu.quasiMeasurePreserving.ae h,hv.quasiMeasurePreserving.ae h]
    with z hz hw
  exact Approaches.pair (p := z) hz hw

end PMix.Weak
