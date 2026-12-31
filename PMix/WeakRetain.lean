module

public import PMix.WeakDouble

/-! # Retain a passive coordinate under a varying transport -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PMix.Weak

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [BorelSpace X] [FirstCountableTopology X]
    [MeasurableSpace Y] [BorelSpace Y] [FirstCountableTopology Y] [SecondCountableTopology Y]
    [HasOuterApproxClosed (X × Y)]

theorem retained {M N : ℕ → ProbabilityMeasure (X × Y)} {m n : ProbabilityMeasure (X × Y)}
    {T : ℕ → X → X} {S : X → X} (ht : Tendsto M atTop (𝓝 m))
    (hf : ∀ j, MeasurePreserving (Prod.map (T j) (id : Y → Y)) (M j) (N j)) (hg : Measurable S)
    (h : ∀ᵐ x ∂(m.map Prod.fst : Measure X), Approaches T S x)
    (ht' : Tendsto N atTop (𝓝 n)) :
    MeasurePreserving (Prod.map S (id : Y → Y)) m n := by
  have hr : MeasurePreserving (Prod.map S (id : Y → Y)) m (m.map (Prod.map S (id : Y → Y))) :=
    ⟨hg.prodMap measurable_id,rfl⟩
  have hl : Tendsto N atTop (𝓝 (m.map (Prod.map S (id : Y → Y)))) := by
    refine push ht hf hr ?_
    have hp : MeasurePreserving (Prod.fst : X × Y → X) (m : Measure (X × Y)) (m.map Prod.fst : Measure X) := ⟨measurable_fst,rfl⟩
    filter_upwards [hp.quasiMeasurePreserving.ae h] with z hz
    apply by_seq
    intro a ha p hp'
    exact (hz.comp (ha.prodMk hp'.fst_nhds)).prodMk_nhds hp'.snd_nhds
  rwa [← tendsto_nhds_unique hl ht']

end PMix.Weak
