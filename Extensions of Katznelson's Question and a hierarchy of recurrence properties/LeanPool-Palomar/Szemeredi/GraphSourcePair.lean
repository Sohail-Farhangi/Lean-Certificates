module
public import Szemeredi.GraphSource

@[expose] public section
noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Topology Classical
namespace Szemeredi.Graph.Suffix.Entry

/-! # Stable convergence after generating the remaining static data -/

variable {Ω U Z Λ T X Y I : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace Z] [MeasurableSpace Λ] [MeasurableSpace T]
    [TopologicalSpace X] [MeasurableSpace X] [SecondCountableTopology X] [BorelSpace X]
    [MetrizableSpace X] [CompactSpace X] [TotallyDisconnectedSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    [MetrizableSpace Y] [CompactSpace Y] [TotallyDisconnectedSpace Y]
    {ρ : Measure Ω} {η : Measure U} {τ : Measure T} {π : Measure Z}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure η] [IsProbabilityMeasure τ]
    [IsProbabilityMeasure π]
    {ν : ProbabilityMeasure Λ} {P : ProbabilityMeasure (Λ × Z)}
    {s : Ω × T → Λ} {v : Λ → Ω} {a : Z → Ω} {q : Ultrafilter I}
    {b : Z → Y} {B : I → Ω × U → Y} {g : Λ → X}

theorem swap_right :
    MeasurePreserving (fun z => ((z.1.1,z.2),z.1.2)) ((ρ.prod η).prod τ) ((ρ.prod τ).prod η) :=
  (measurePreserving_prodAssoc ρ τ η).symm.comp
    (((MeasurePreserving.id ρ).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc ρ η τ))

theorem combine_source
    (h : Moments.Listing.Stable (ρ.prod η) π Prod.fst B a b (q : Filter I))
    (ha : Measurable a) (hb : Measurable b) (hB : ∀ i, Measurable (B i))
    (hs : MeasurePreserving s (ρ.prod τ) (ν : Measure Λ))
    (hv : Measurable v) (he : ∀ z, v (s z) = z.1) (hg : Measurable g)
    (hP : MeasurePreserving (fun z => (s (a z.1,z.2),z.1)) (π.prod τ)
      (P : Measure (Λ × Z))) :
    Tendsto (fun i => (Bits.independent η ν).map
      (fun z => (g z.1,B i (v z.1,z.2)))) (q : Filter I)
      (𝓝 (P.map (fun z => (g z.1,b z.2)))) := by
  have ho : MeasurePreserving (fun z => (s (z.1.1,z.2),z.1.2)) ((ρ.prod η).prod τ)
      ((ν : Measure Λ).prod η) :=
    (hs.prod (MeasurePreserving.id _)).comp swap_right
  have hn (i : I) : Measurable (fun z : Λ × U => (g z.1,B i (v z.1,z.2))) :=
    (hg.comp measurable_fst).prodMk ((hB i).comp (hv.prodMap measurable_id))
  have hr (i : I) : MeasurePreserving (fun z => (g (s (z.1.1,z.2)),B i z.1)) ((ρ.prod η).prod τ)
      ((Bits.independent η ν).map (fun z => (g z.1,B i (v z.1,z.2))) : Measure (X × Y)) := by
    have hm : MeasurePreserving (fun z => (g z.1,B i (v z.1,z.2))) ((ν : Measure Λ).prod η)
        ((Bits.independent η ν).map (fun z => (g z.1,B i (v z.1,z.2))) : Measure (X × Y)) :=
      ⟨hn i,rfl⟩
    simpa only [Function.comp_def,he] using hm.comp ho
  have hl : MeasurePreserving (fun z => (g (s (a z.1,z.2)),b z.1)) (π.prod τ)
      (P.map (fun z => (g z.1,b z.2)) : Measure (X × Y)) :=
    (show MeasurePreserving (fun z => (g z.1,b z.2)) (P : Measure (Λ × Z))
      (P.map (fun z => (g z.1,b z.2)) : Measure (X × Y)) from ⟨hg.prodMap hb,rfl⟩).comp hP
  apply Bits.pair
  intro A hA C hC
  have hd := hA.isOpen.measurableSet.prod hC.isOpen.measurableSet
  simp_rw [← (hr _).measureReal_preimage hd.nullMeasurableSet, ← hl.measureReal_preimage hd.nullMeasurableSet]
  exact h.input measurable_fst ha τ (hg.comp hs.measurable) hA.isOpen.measurableSet hC

end Szemeredi.Graph.Suffix.Entry
