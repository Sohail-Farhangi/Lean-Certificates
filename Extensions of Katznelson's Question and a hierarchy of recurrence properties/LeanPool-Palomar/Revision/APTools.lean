module
public import Revision.ALemma

/-! Basic algebra of probability lists for the polynomial averaging comparison. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
namespace Weight
variable (α β : Weight)

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem avg_sub (f g : ℤ → E) :
    α.avg (fun n => f n - g n) = α.avg f - α.avg g := by
  simp only [avg,smul_sub,sum_sub_distrib]
theorem avg_add (f g : ℤ → E) :
    α.avg (fun n => f n + g n) = α.avg f + α.avg g := by
  simp only [avg,smul_add,sum_add_distrib]
theorem switch (f : ℤ → ℤ → E) :
    α.avg (fun m => β.avg (fun n => f m n)) = β.avg (fun n => α.avg (fun m => f m n)) := by
  simp only [avg,smul_sum,← mul_smul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm]

end

theorem monotone {f g : ℤ → ℝ} (h : ∀ i, f (α.t i) ≤ g (α.t i)) :
    α.avg f ≤ α.avg g :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (α.nn i))
end Weight

end Katznelson.Lifting.Averaging
end
