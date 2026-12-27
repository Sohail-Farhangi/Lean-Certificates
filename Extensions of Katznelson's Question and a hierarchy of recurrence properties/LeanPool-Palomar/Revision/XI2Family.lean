module
public import Revision.UFApprox
public import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! Pullback events modulo the base measure. The levels need only be directed modulo null sets. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal

namespace Levels
variable {Y : Process} {I : Type} {X : I → Process} (p : ∀ i, Factor Y (X i))

def Events (i : I) : Set (Set Y.Y) :=
  {A | MeasurableSet A ∧ ∃ B, MeasurableSet B ∧ A =ᵐ[Y.μ] (p i).π ⁻¹' B}

def Early : Set (Set Y.Y) := {A | ∃ i, A ∈ Events p i}

theorem early_ring [Nonempty I] (h : Directed (· ⊆ ·) (Events p)) : IsSetRing (Early p) := by
  constructor
  · exact ⟨Classical.arbitrary I,MeasurableSet.empty,∅,MeasurableSet.empty,EventuallyEq.rfl⟩
  · rintro A B ⟨i,hi⟩ ⟨j,hj⟩
    obtain ⟨k,hi',hj'⟩ := h i j
    obtain ⟨ha,U,hu,he⟩ := hi' hi
    obtain ⟨hb,V,hv,hf⟩ := hj' hj
    refine ⟨k,ha.union hb,U ∪ V,hu.union hv,?_⟩
    filter_upwards [he,hf] with y hy hz
    exact propext (or_congr (iff_of_eq hy) (iff_of_eq hz))
  rintro A B ⟨i,hi⟩ ⟨j,hj⟩
  obtain ⟨k,hi',hj'⟩ := h i j
  obtain ⟨ha,U,hu,he⟩ := hi' hi
  obtain ⟨hb,V,hv,hf⟩ := hj' hj
  refine ⟨k,ha.diff hb,U \ V,hu.diff hv,?_⟩
  filter_upwards [he,hf] with y hy hz
  exact propext (and_congr (iff_of_eq hy) (not_congr (iff_of_eq hz)))
end Levels

end Katznelson.Lifting
end
