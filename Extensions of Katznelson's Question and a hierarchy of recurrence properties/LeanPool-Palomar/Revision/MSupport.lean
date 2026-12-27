module
public import Revision.MProcess

/-! Full support and the passage from admissible measurable returns to open-set returns. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {S : System Y} {μ : ProbabilityMeasure Y}

theorem positive_open (hs : S.Minimal) (hμ : S.InvariantLaw μ)
    {U : Set Y} (ho : IsOpen U) (hn : U.Nonempty) : (measured hμ).Pos U := by
  refine ⟨ho.measurableSet,pos_iff_ne_zero.mpr fun h => ?_⟩
  have he : (⋃ i, S i ⁻¹' U) = Set.univ :=
    Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr (hs y U ho hn)
  have hz : (μ : Measure Y) (⋃ i, S i ⁻¹' U) = 0 := measure_iUnion_null fun i => by
    rw [(hμ i).measure_preimage ho.measurableSet.nullMeasurableSet]; exact h
  rw [he,measure_univ] at hz
  exact one_ne_zero hz

theorem open_of_returns {R : Set ℕ} (hs : S.Minimal) {hμ : S.InvariantLaw μ}
    (h : AdmissibleReturns R (measured hμ)) : S.Recurrent R := by
  intro U ho hn
  obtain ⟨t,ht,hp,_,hr⟩ := h _ (positive_open hs hμ ho hn)
    1 (fun _ => id) (fun _ => Admissible.var) 0
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hr.ne'
  obtain ⟨hx',hh⟩ := (measured hμ).mem.mp hx
  exact ⟨t,ht,hp,x,hx',hh _ ⟨0,rfl⟩⟩

end Katznelson.Lifting
end
