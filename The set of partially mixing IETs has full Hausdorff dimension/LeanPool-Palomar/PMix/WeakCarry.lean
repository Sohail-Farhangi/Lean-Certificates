module

public import PMix.WeakDouble

/-! # Passing a transport identity to the limit using both marginals -/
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

theorem carry {N : ℕ → ProbabilityMeasure (X × X)} {n : ProbabilityMeasure (X × X)}
    (ht : Tendsto M atTop (𝓝 m))
    (hf : ∀ j, MeasurePreserving (Prod.map (T j) (T j)) (M j) (N j)) (hg : Measurable S)
    (h : ∀ᵐ x ∂ν, Approaches T S x)
    (hu : MeasurePreserving Prod.fst (m : Measure (X × X)) ν)
    (hv : MeasurePreserving Prod.snd (m : Measure (X × X)) ν)
    (ht' : Tendsto N atTop (𝓝 n)) : MeasurePreserving (Prod.map S S) m n := by
  have hr : MeasurePreserving (Prod.map S S) m (m.map (Prod.map S S)) := ⟨hg.prodMap hg,rfl⟩
  have hl : Tendsto N atTop (𝓝 (m.map (Prod.map S S))) := by
    refine push ht hf hr ?_
    filter_upwards [hu.quasiMeasurePreserving.ae h,hv.quasiMeasurePreserving.ae h]
      with z hz hw
    exact Approaches.pair (p := z) hz hw
  rwa [← tendsto_nhds_unique hl ht']

end PMix.Weak
