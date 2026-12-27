module
public import Revision.AJTimes

/-! Finite empirical measures: exact diagonal invariance and exact common marginals at every length. -/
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
variable (Z : Process)

def run [TopologicalSpace Z.Y] : System (Path Z) where
  run t := slide Z (b t)
  zero := slide_zero _
  add i j := by rw [b_add]; exact slide_add Z _ _
  cont _ := continuous_pi fun _ => continuous_apply _

theorem transported (n : ℤ) (v : Pair) :
    (atTime Z n).map (slide Z v) = atTime Z (n + v.2) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,atTime,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (slide_meas _ _) (track_meas _ _),atTime,ProbabilityMeasure.toMeasure_map]
  have he : slide Z v ∘ track Z n = track Z (n+v.2) ∘ Z.R v.1 := funext (track_shift Z n v)
  rw [he,← Measure.map_map (track_meas _ _) (Z.mp _).measurable]
  change Measure.map _ (Measure.map _ Z.μ) = _
  rw [(Z.mp v.1).map_eq]
  rfl

theorem at_coord (n : ℤ) (p : Poly) :
    (atTime Z n).map (fun z => z p) = law Z := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,atTime,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_pi_apply _) (track_meas _ _)]
  exact (Z.mp _).map_eq

def stage (n : ℕ) :=
  Katznelson.mix (Finset.range (n+1)) (by simp) (fun j => atTime Z ((j:ℤ)+1))

theorem stage_coord (n : ℕ) (p : Poly) :
    (stage Z n).map (fun z => z p) = law Z := by
  rw [stage,mix_map _ _ (measurable_pi_apply p)]
  simp only [at_coord,mix_const]

theorem stage_fixed (n : ℕ) (m : ℤ) :
    (stage Z n).map (slide Z (m,0)) = stage Z n := by
  rw [stage,mix_map _ _ (slide_meas _ _)]
  simp only [transported,add_zero]

end Joining

end Katznelson.Lifting.Averaging
end
