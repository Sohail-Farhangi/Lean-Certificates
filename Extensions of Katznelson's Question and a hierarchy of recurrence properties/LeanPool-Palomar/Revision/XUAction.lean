module
public import Revision.Prescribe
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! The action by preimages on the completed measure algebra. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase.Sections
open Finset
open Set Filter Topology Function MeasureTheory
open TopologicalSpace

open scoped ENNReal symmDiff
open UniformSpace

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] {T : System X} {S : System Y}
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}

abbrev Space (μ : ProbabilityMeasure X) := MeasuredSets (μ : Measure X)

def back (h : T.InvariantLaw μ) (n : ℤ) (A : Space μ) : Space μ :=
  ⟨T n ⁻¹' (A : Set X), A.2.preimage (h n).measurable⟩

theorem iso (h : T.InvariantLaw μ) (n : ℤ) : Isometry (back h n) := by
  intro A B
  rw [MeasuredSets.edist_def,MeasuredSets.edist_def]
  exact (h n).measure_preimage (A.2.symmDiff B.2).nullMeasurableSet

def lift (h : T.InvariantLaw μ) : System (Completion (Space μ)) where
  run n := Completion.map (back h n)
  cont n := (iso h n).completion_map.continuous
  zero x := by
    refine Completion.induction_on x (isClosed_eq (iso h _).completion_map.continuous continuous_id) ?_
    intro A
    rw [Completion.map_coe (iso h _).uniformContinuous]
    have e : back h 0 A = A := by
      apply Subtype.ext
      change T 0 ⁻¹' _ = _
      rw [show T 0 = id from funext T.zero,Set.preimage_id]
      rfl
    rw [e]
  add a b x := by
    refine Completion.induction_on x (isClosed_eq (iso h _).completion_map.continuous
      ((iso h a).completion_map.continuous.comp (iso h b).completion_map.continuous)) ?_
    intro A
    simp only [Completion.map_coe (iso h _).uniformContinuous]
    have e : back h (a+b) A = back h a (back h b A) := by
      apply Subtype.ext
      change T (a+b) ⁻¹' (A : Set X) = T a ⁻¹' (T b ⁻¹' (A : Set X))
      rw [add_comm,show T (b+a) = T b ∘ T a from funext (T.add _ _),Set.preimage_comp]
    rw [e]

theorem lift_map (h : T.InvariantLaw μ) (n : ℤ) (A : Space μ) :
    lift h n A = ↑(back h n A) := Completion.map_coe (iso h _).uniformContinuous _


end Katznelson.ZeroCase.Sections
end
