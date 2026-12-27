module
public import Revision.AJErgodic
public import Revision.ZMPCapture

/-! The affine group on the polynomial path coordinates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
open Polynomial Degree Clock Joining
variable (Z : Process)
def reindex (u : Poly) (t : ℤ) (z : Joining.Path Z) (p : Poly) := z (u + taylor t p)

theorem r_meas (u : Poly) (t : ℤ) : Measurable (reindex Z u t) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem r_const (v : Pair) : reindex Z (C v.1) v.2 = slide Z v := by
  funext z p; simp only [reindex,slide,add_comm]

theorem r_add (u v : Poly) (t s : ℤ) :
    reindex Z v s ∘ reindex Z u t = reindex Z (u + taylor t v) (t+s) := by
  funext z p
  simp only [Function.comp_def,reindex,map_add,taylor_taylor,add_assoc]

theorem r_zero (z : Joining.Path Z) : reindex Z 0 0 z = z := by
  funext p
  simp [reindex]

theorem r_time (u : Poly) (n : ℤ) :
    (atTime Z n).map (reindex Z u 0) = atTime Z n := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,atTime,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (r_meas _ _ _) (track_meas _ _)]
  have he : reindex Z u 0 ∘ track Z n = track Z n ∘ Z.R (u.eval n) := by
    funext y p
    simp only [Function.comp_def,track,reindex,taylor_zero,eval_add,add_comm (u.eval n),Z.add]
  rw [he,← Measure.map_map (track_meas _ _) (Z.mp _).measurable]
  change Measure.map _ (Measure.map _ Z.μ) = _
  rw [(Z.mp _).map_eq]
  rfl

theorem r_stage (u : Poly) (n : ℕ) :
    (stage Z n).map (reindex Z u 0) = stage Z n := by
  rw [stage,mix_map _ _ (r_meas _ _ _)]
  simp only [r_time]
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
