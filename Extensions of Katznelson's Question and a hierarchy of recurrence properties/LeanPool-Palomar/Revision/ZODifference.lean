module
public import Revision.ZOIsometry

/-! Control the displacement of every member of a stationary Gram array by the same operator norm. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Rotate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (v : Pair → E)
theorem iterate (g : Field v ≃ₗᵢ[ℝ] Field v) (hg : ∀ a, g (row v a) = row v (a+b 1))
    (n : ℕ) (a : Pair) :
    ((g : Field v →L[ℝ] Field v)^n) (row v a) = row v (a+b n) := by
  induction n with
  | zero => simp [b_zero]
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,Nat.cast_succ,b_add,← add_assoc]
    exact hg _

theorem estimate (g : Field v ≃ₗᵢ[ℝ] Field v) (hg : ∀ a, g (row v a) = row v (a+b 1))
    (n : ℕ) (a : Pair) :
    ‖v (a+b n) - v a‖^2 ≤ ‖(g : Field v →L[ℝ] Field v)^n - 1‖^2 * ‖v a‖^2 := by
  have hh := (((g : Field v →L[ℝ] Field v)^n - 1)).le_opNorm (row v a)
  rw [sub_apply,one_apply_eq_self,iterate v g hg] at hh
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hh 2
end Rotate

end Katznelson.Lifting.Averaging.ZeroMean
end
