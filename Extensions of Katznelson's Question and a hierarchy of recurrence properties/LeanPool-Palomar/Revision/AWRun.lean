module
public import Revision.AWMSum

/-! Long intervals with unrestricted left endpoints. A shift by one changes only their endpoints. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree Clock
open scoped ComplexConjugate
namespace Walsh

structure Run where
  m : ℕ → ℕ
  left : ℕ → ℤ
  large : ∀ i, i ≤ m i

namespace Run
variable (B : Run)
def atI (i : ℕ) : Weight := shift (B.left i) (block (B.m i))

theorem form (i : ℕ) (f : ℤ → ℝ) :
    (B.atI i).avg f =
      ((B.m i:ℝ)+1)⁻¹ * ∑ n ∈ Finset.range (B.m i+1), f ((n:ℤ)+1+B.left i) := by
  rw [atI,shift_avg,avg]
  change ∑ j : Fin (B.m i+1), ((B.m i:ℝ)+1)⁻¹ * f ((j.val:ℤ)+1+B.left i) = _
  rw [← Finset.mul_sum,Finset.sum_range]

theorem edge (i : ℕ) (f : ℤ → ℝ) :
    (B.atI i).avg (fun t => f (t+1)) - (B.atI i).avg f =
      ((B.m i:ℝ)+1)⁻¹ *
      (f (((B.m i+1:ℕ):ℤ)+1+B.left i) - f (0+1+B.left i)) := by
  rw [form,form,← mul_sub,← Finset.sum_sub_distrib]
  congr 1
  let g (k : ℕ) := f ((k:ℤ)+1+B.left i)
  have he (n : ℕ) : f ((n:ℤ)+1+B.left i+1) = g (n+1) := by
    unfold g; push_cast; rw [add_right_comm]
  simp_rw [he]
  simpa only [g,Nat.cast_zero] using Finset.sum_range_sub g (B.m i+1)

end Run
end Walsh

end Katznelson.Lifting.Averaging
end
