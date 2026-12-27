module
public import Revision.XCPHull

/-! Orbit measures of the indicator sequence recover the exact translated interval counts. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory Paper
open scoped ENNReal BoundedContinuousFunction

variable (A : Set ℤ)

def readOne : Y A →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨(one A).indicator (fun _ => 1),
    (clopen A).continuous_indicator continuous_const⟩

theorem cylinder (μ : ProbabilityMeasure (Y A)) :
    ∫ x, readOne A x ∂(μ : Measure (Y A)) = (μ : Measure (Y A)).real (one A) := by
  change ∫ x, (one A).indicator (fun _ => (1:ℝ)) x ∂(μ : Measure _) = _
  rw [integral_indicator (clopen A).isOpen.measurableSet]
  simp

theorem empirical (a : ℤ) (m : ℕ) :
    ∫ x, readOne A x ∂((shift A).orbitLaw (point (atShift A (a+1))) m : Measure _) =
      proportion A (m+1) a := by
  classical
  rw [empirical_value,proportion,Nat.cast_add,Nat.cast_one,div_eq_inv_mul]
  congr 1
  have h (i : ℕ) : readOne A (shift A i (atShift A (a+1))) =
      if a+1+i ∈ A then (1:ℝ) else 0 := by
    have he : shift A i (atShift A (a+1)) ∈ one A ↔ a+1+i ∈ A := by
      change word A (0+i+(a+1)) = true ↔ _
      simp [word,add_comm (i:ℤ)]
    change (one A).indicator (fun _ => (1:ℝ)) (shift A i (atShift A (a+1))) = _
    simp only [Set.indicator,he]
  simp_rw [h]
  rw [Finset.sum_boole]

end Katznelson.Correspondence
end
