module
public import Revision.GInverse

/-! Elementary estimates on powers of contractions, for the no-small-subgroups argument. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace LinearTests
variable {E : Type} [NormedRing E]

theorem first_order {x : E} (hx : ∀ k : ℕ, ‖x^k‖ ≤ 1) (m : ℕ) :
    ‖x^m-1‖ ≤ m*‖x-1‖ ∧
    ‖x^m-1-m • (x-1)‖ ≤ (m*‖x-1‖)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := norm_nonneg (x-1)
    have he : x^(m+1) - 1 = x^m-1+x^m*(x-1) := by
      rw [pow_succ,mul_sub,mul_one]; abel
    rw [he,Nat.cast_succ,succ_nsmul]
    constructor
    · refine ((norm_add_le _ _).trans (add_le_add ih.1 (norm_mul_le _ _))).trans ?_
      nlinarith [mul_le_mul_of_nonneg_right (hx m) h]
    rw [show x^m-1+x^m*(x-1)-(m • (x-1)+(x-1)) =
      x^m-1-m • (x-1) + (x^m-1)*(x-1) by rw [sub_mul,one_mul]; abel]
    refine ((norm_add_le _ _).trans (add_le_add ih.2
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih.1 h)))).trans ?_
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sq_nonneg ‖x-1‖)]

end LinearTests

end Katznelson.Expressions
end
