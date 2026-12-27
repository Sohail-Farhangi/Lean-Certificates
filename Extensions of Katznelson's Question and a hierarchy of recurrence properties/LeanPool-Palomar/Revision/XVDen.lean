module
public import Revision.XVIdeal

/-! One denominator clears the values at all integers. -/
@[expose] public section
noncomputable section
namespace Katznelson.Layers
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions RightGroup Filter

open Polynomial
theorem clears (q : R) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℤ, ∃ a : ℤ, (d:ℚ) * q.eval (n:ℚ) = a := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d,hd,h⟩ := hp
    obtain ⟨e,he,k⟩ := hq
    refine ⟨d*e,mul_pos hd he,fun n => ?_⟩
    obtain ⟨a,ha⟩ := h n
    obtain ⟨b,hb⟩ := k n
    refine ⟨e*a+d*b,?_⟩
    rw [eval_add]
    push_cast
    rw [← ha,← hb]
    ring
  | monomial k x =>
    refine ⟨x.den,Nat.pos_of_ne_zero x.den_nz,fun n => ⟨x.num*n^k,?_⟩⟩
    rw [← C_mul_X_pow_eq_monomial,eval_mul,eval_C,eval_pow,eval_X,← mul_assoc,
      mul_comm _ x, Rat.mul_den_eq_num,Int.cast_mul,Int.cast_pow]


end Katznelson.Layers
end
