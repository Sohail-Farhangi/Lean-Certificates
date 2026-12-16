module
public import Katznelson.Cost
public import Katznelson.Empirical

/-! Existence of a lift through a continuous surjection, by finite
Boolean partitions of the target. No measurable section is assumed. -/
@[expose] public section
noncomputable section
namespace Katznelson
open MeasureTheory Filter Topology Set TopologicalSpace Function
open scoped ENNReal

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

theorem law_eq_of_open [MetrizableSpace Y] {μ ν : ProbabilityMeasure Y}
    (h : ∀ V, IsOpen V → (μ : Measure Y) V ≤ (ν : Measure Y) V) : μ = ν := by
  have ht : Tendsto (fun _ : ℕ => ν) atTop (𝓝 μ) :=
    tendsto_of_forall_isOpen_le_liminf' (μs := fun _ => ν) fun V hv => by
      rw [liminf_const]; exact h V hv
  exact tendsto_nhds_unique ht tendsto_const_nhds

omit [TopologicalSpace X] [BorelSpace X] in
theorem finite_matching {f : X → Y} (hf : Surjective f)
    (s : Finset {U : Set Y // IsOpen U}) :
    ∃ g : Y → X, Measurable g ∧ ∀ U ∈ s, (f ∘ g) ⁻¹' U.val = U.val := by
  classical
  let c (y : Y) (i : s) : Prop := y ∈ i.val.val
  have hc : Measurable c := Measurable.of_eval fun i =>
    measurableSet_setOfPred.mp i.val.property.measurableSet
  let r : Y → range c := fun y => ⟨c y,y,rfl⟩
  have hr : Measurable r := hc.subtype_mk
  have h : ∀ t : range c, ∃ x, c (f x) = t.val := by
    rintro ⟨_,y,rfl⟩
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨x,rfl⟩
  choose l hl using h
  refine ⟨l ∘ r,(measurable_of_finite l).comp hr,?_⟩
  intro U hU
  ext y
  exact Iff.of_eq (congrFun (hl (r y)) ⟨U,hU⟩)

theorem lift_law [MetrizableSpace X] [MetrizableSpace Y] [CompactSpace X]
    {f : X → Y} (hf : Continuous f) (hs : Surjective f) (ν : ProbabilityMeasure Y) :
    ∃ μ : ProbabilityMeasure X, μ.map f = ν := by
  let C (U : {U : Set Y // IsOpen U}) := {μ : ProbabilityMeasure X |
    (μ : Measure X) (f ⁻¹' U.val) ≤ (ν : Measure Y) U.val}
  have hc (U) : IsClosed (C U) :=
    (law_lsc (U.property.preimage hf)).isClosed_preimage _
  have hn (s : Finset {U : Set Y // IsOpen U}) : (⋂ i ∈ s, C i).Nonempty := by
    obtain ⟨g,hg,he⟩ := finite_matching hs s
    refine ⟨ν.map g,mem_iInter₂.mpr fun i hi => ?_⟩
    change (ν.map g : Measure X) (f ⁻¹' i.val) ≤ _
    rw [ProbabilityMeasure.map_apply' _ hg.aemeasurable
      (i.property.measurableSet.preimage hf.measurable),← preimage_comp,he i hi]
  obtain ⟨μ,hμ⟩ := CompactSpace.iInter_nonempty hc hn
  refine ⟨μ,law_eq_of_open fun V hv => ?_⟩
  rw [ProbabilityMeasure.map_apply' _ hf.measurable.aemeasurable hv.measurableSet]
  exact mem_iInter.mp hμ ⟨V,hv⟩

end Katznelson
end
