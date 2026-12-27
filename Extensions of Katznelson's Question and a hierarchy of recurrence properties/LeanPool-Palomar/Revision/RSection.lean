module
public import Revision.RSelect

/-! Measurable lifting through arbitrary continuous images of second countable compact spaces. -/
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

variable [SecondCountableTopology X] [mx : MeasurableSpace X] [BorelSpace X] [Nonempty X]

theorem lift {f : X → Y} (hf : Continuous f) {g : Z → Y} (hg : Measurable g)
    (he : ∀ z, g z ∈ Set.range f) : ∃ b : Z → X, Measurable b ∧ ∀ z, f (b z) = g z := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨V,hv,_,_⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  obtain ⟨u,hu⟩ := (countable_countableBasis X).exists_eq_range ⟨V,hv⟩
  have hd (n : ℕ) : IsClosed (u n)ᶜ :=
    (isOpen_of_mem_countableBasis (by rw [hu]; exact Set.mem_range_self n)).isClosed_compl
  obtain ⟨b,hb,hm⟩ := (initial hf hg he).select _ hd
  refine ⟨b,?_,hb⟩
  rw [show mx = MeasurableSpace.generateFrom (countableBasis X) from
    BorelSpace.measurable_eq.trans (isBasis_countableBasis X).borel_eq_generateFrom]
  apply measurable_generateFrom
  intro U hU
  rw [hu] at hU
  obtain ⟨n,rfl⟩ := hU
  exact MeasurableSet.of_compl (hm n)

end Reduction

end Katznelson.Lifting
end
