module
public import Covers.CutTest
public import Covers.VisitTests
public import Covers.Assign
public import Covers.DeckLaw

/-! A uniform integral comparison with the common base marginal. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)
open scoped ENNReal

open Belief Belief.Law
variable {B} {μ : ProbabilityMeasure D.X}
open Refreshing
set_option synthInstance.maxSize 1024

variable {t n : ℕ} {s : Grid} {f : C(Ambient S,ℝ)} {p : S} {ε : ℝ}

theorem compare_int (h : B.flow.InvariantLaw μ) (hp : Accurate D err p μ)
    (ht : n ≤ t) (he : 0 ≤ ε) (hs : Scrubs (D.F t) s (Refreshing.test D.ps t f) ε)
    (hc : ∀ x y, agree n x y → |f x - f y| ≤ ε) :
    |(∫ x, f x.val ∂(μ:Measure D.X)) - ∫ x, D.shared t s f p (D.base x) ∂(μ:Measure D.X)| ≤
      (ε+ε) + (err t).toReal * (2*‖f‖) := by
  let E := {x : D.X | profile t x ≠ Law.point p}
  have hm : MeasurableSet E := (isOpen_ne_fun (profile_cont _) continuous_const).measurableSet
  have hv : Continuous (fun x => D.shared t s f p (D.base x)) :=
    (D.shared_cont t s f p).comp D.base_cont
  rw [← D.sampled_eq t s f h]
  refine (ignore_bad (D.sampled_int t s f h) (intg hv) hm (add_nonneg he he)
    (D.sampled_bound _ _ _) (fun x => D.shared_bound _ _ _ _ _) (fun x hx =>
      D.compare ht hc hs x (not_not.mp hx))).trans ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply ENNReal.toReal_mono _ (hp t)
  unfold err testWeight
  simp_rw [pow_add,ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two]
  finiteness

end Katznelson.Eleven.Tempo
end
