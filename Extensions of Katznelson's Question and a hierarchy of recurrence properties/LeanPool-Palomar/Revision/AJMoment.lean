module
public import Revision.AJError
public import Revision.AJRead

/-! Exact cylinder integral of the empirical measure with the interval convention [1,m+1]. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock
open scoped BoundedContinuousFunction ComplexConjugate
namespace Joining
variable {Z : Process}

theorem integrable (w : Word Z) (μ : ProbabilityMeasure (Path Z)) :
    Integrable (read w) (μ : Measure (Path Z)) := by
  obtain ⟨c,_,hc⟩ := bounded w
  exact read_int (read_meas w) c hc

theorem single (w : Word Z) (t : ℤ) :
    (∫ z, read w z ∂(atTime Z t : Measure (Path Z))) = ∫ y, Word.raw w t y ∂Z.μ := by
  rw [atTime,ProbabilityMeasure.toMeasure_map,integral_map (track_meas Z t).aemeasurable
    (read_meas w).aestronglyMeasurable]
  simp only [read_original]
  rfl

theorem stage_int (w : Word Z) (m : ℕ) :
    (∫ z, read w z ∂(stage Z m : Measure (Path Z))) =
      (Weight.block m).avg (fun n => ∫ y, Word.raw w n y ∂Z.μ) := by
  rw [stage,mix_coe,integral_smul_measure,integral_finsetSum_measure
    (fun _ _ => integrable _ _),ENNReal.toReal_inv,ENNReal.toReal_natCast,
    Finset.card_range,Nat.cast_add,Nat.cast_one,Finset.sum_range,Finset.smul_sum]
  simp only [single]
  rfl

def Moments (J : Law Z) :=
  ∀ w : Word Z, Tendsto
    (fun m => (Weight.block m).avg (fun t => ∫ y, Word.raw w t y ∂Z.μ))
    atTop (𝓝 (∫ z, read w z ∂(J.ξ : Measure (Path Z))))

end Joining

end Katznelson.Lifting.Averaging
end
