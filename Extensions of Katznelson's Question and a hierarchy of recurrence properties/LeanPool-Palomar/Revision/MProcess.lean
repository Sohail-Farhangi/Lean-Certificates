module
public import Revision.VResult

/-! From invariant laws on compact systems to the pair test for ergodicity. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    {T : System Y} {μ : ProbabilityMeasure Y}

abbrev measured (h : T.InvariantLaw μ) : Process :=
  ⟨Y,inferInstance,μ,inferInstance,T.run,T.zero,T.add,h⟩

theorem pair_ergodic (he : T.ErgodicLaw μ) : (measured he.1).Ergodic := by
  intro A B ha hb
  change Set Y at A B
  let U := ⋃ i, T i ⁻¹' B
  have hm : MeasurableSet U := MeasurableSet.iUnion (fun i => (he.1 i).measurable hb.1)
  have hi (j : ℤ) : T j ⁻¹' U = U := by
    ext y
    simp only [U,Set.mem_preimage,Set.mem_iUnion,← T.add]
    exact ⟨by rintro ⟨i,h⟩; exact ⟨i+j,h⟩,by rintro ⟨i,h⟩; exact ⟨i-j,by simpa using h⟩⟩
  rcases he.2 U hm (fun j => by rw [hi]) with hz | hz
  · have hs : B ⊆ U := fun x hx => Set.mem_iUnion.mpr ⟨0,by simpa [T.zero]⟩
    exact (hb.2.ne' (measure_mono_null hs hz)).elim
  by_contra hn
  have hh : ∀ i, (μ : Measure Y) (A ∩ T i ⁻¹' B) = 0 := by
    intro i
    by_contra h
    exact hn ⟨i,ha.1.inter ((he.1 i).measurable hb.1),pos_iff_ne_zero.mpr h⟩
  have ht : (μ : Measure Y) (A ∩ U) = 0 := by
    rw [show A ∩ U = _ from Set.inter_iUnion A (fun i => T i ⁻¹' B)]
    exact measure_iUnion_null hh
  exact ha.2.ne' (measure_mono_null (show A ⊆ A ∩ U ∪ Uᶜ by grind)
    (measure_union_null ht hz))

end Katznelson.Lifting
end
