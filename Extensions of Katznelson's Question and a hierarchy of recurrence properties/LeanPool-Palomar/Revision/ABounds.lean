module
public import Revision.AConvolution
public import Revision.AUnit

/-! Convolution by a probability preserves every previously attained error bound. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem Weight.bound (α : Weight) {f : ℤ → E} {x : E} {r : ℝ}
    (hf : ∀ i, dist (f (α.t i)) x ≤ r) : dist (α.avg f) x ≤ r := by
  have hc := convex_closedBall x r
  exact hc.sum_mem (z:=fun i => f (α.t i)) (fun i _ => α.nn i) α.mass (fun i _ => hf i)

end
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
namespace Powers
variable (U : Powers E)
theorem contract (α β : Weight) (x : E) :
    dist ((α.mix β).avg (fun i => U.A i x)) (U.proj x) ≤
      dist (β.avg (fun i => U.A i x)) (U.proj x) := by
  rw [Weight.avg_mix]
  apply Weight.bound
  intro i
  have he (a : ℤ) : β.avg (fun b => U.A (a+b) x) = U.A a (β.avg (fun b => U.A b x)) := by
    simp only [Weight.avg,U.add,map_sum,map_smul]
  rw [he]
  have h := (U.A (α.t i)).isometry.dist_eq (β.avg (fun b => U.A b x)) (U.proj x)
  rw [U.all (U.fixed_proj x)] at h
  exact h.le
end Powers

end Katznelson.Lifting.Averaging
end
