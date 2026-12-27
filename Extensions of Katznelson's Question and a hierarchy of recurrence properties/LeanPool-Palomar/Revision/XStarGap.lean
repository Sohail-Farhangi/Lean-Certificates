module
public import Revision.RTheoremB

/-! The numerical gap following (14.1), in the operator norm. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack.Star
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Hull Hull.Motion CentralShift DualGraph Drive Lifting
open scoped Matrix.Norms.L2Operator Tower.Chain
variable {n : ℕ}

theorem gap (x y : Mat 2) (hx : ‖x-1‖ < 1/4) (hy : ‖y-1‖ < 1/4) :
    3/2 < ‖y + x‖ := by
  have he : ‖(1:Mat 2) + 1‖ = 2 := by
    rw [← two_smul ℝ, norm_smul, norm_one, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hh := norm_sub_le (y+x) ((y-1)+(x-1))
  rw [show (y+x)-((y-1)+(x-1)) = 1+1 by abel,he] at hh
  linarith [norm_add_le (y-1) (x-1)]

end Katznelson.Stack.Star
end
