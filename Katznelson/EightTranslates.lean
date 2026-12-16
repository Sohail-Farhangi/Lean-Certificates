module
public import Katznelson.DoubleLarge
public import Katznelson.DoubleCover
public import Katznelson.DoubleLaw
public import Katznelson.NilFour

@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace

/-- Syndetic two-largeness, exact graph chromatic number and the
strictly ergodic eight-translate witness all for the very same D. -/
theorem eight_translates :
    ∃ (D : Set ℕ) (Y : Binary) (F : (Y.states × Bool) ≃ₜ (Y.states × Bool))
      (U : Set (Y.states × Bool)),
      0 ∉ D ∧ NilBohr.Syndetic D ∧ NilBohr.TwoLarge D ∧ ChromaticNumber D 8 ∧
      (∀ x, Dense (Set.range (fun n : ℤ => (F ^ n) x))) ∧
      (∃! μ : ProbabilityMeasure (Y.states × Bool),
        MeasurePreserving F (μ : Measure (Y.states × Bool)) μ) ∧
      IsClopen U ∧ U.Nonempty ∧ (⋃ i : Fin 8, (F : _ → _)^[i.val] ⁻¹' U) = univ ∧
      missed F D U := by
  obtain ⟨R,Y,h,hR⟩ := nil_four
  have hm := h.exactly_four
  obtain ⟨hz,_,_,hs,hf,ha⟩ := h
  have hu : ∃! μ, (action (shift Y)).InvariantLaw μ := by
    rw [shift,recover]; exact hs
  refine ⟨Double.distances R,Y,Double.lift (shift Y),Y.one ×ˢ {false},
    Double.no_zero hz,Double.syndetic _,Double.large hR,Double.eight hm,
    (minimal_iff _).mp (Double.minimal _ ((minimal_iff _).mpr (dense_orbits Y))),
    ?_,?_,?_,?_,Double.avoids _ _ (misses hz ha)⟩
  · simp_rw [← invariant_iff]
    exact Double.unique_lift _ hu
  · exact Y.clopen.prod ⟨isClosed_discrete _,isOpen_discrete _⟩
  · obtain ⟨x,hx⟩ := ha.1
    exact ⟨(x,false),hx,rfl⟩
  apply Double.covered
  rw [shift,recover]
  exact hf

end Katznelson.Paper
end
