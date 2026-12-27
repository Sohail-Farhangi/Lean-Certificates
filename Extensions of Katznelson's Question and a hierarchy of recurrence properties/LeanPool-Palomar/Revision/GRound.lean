module
public import Revision.GCarry

/-! One extra column realizes a rounded scalar multiple of any off-diagonal entry. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Register
variable (A : Register)

def enlarged (a : ℝ) (j : A.I) : Register where
  I := Option A.I
  fin := inferInstance
  wt
    | none => 0
    | some i => A.wt i + 1
  M t
    | none,none => 1
    | none,some _ => 0
    | some i,none => A.rc a j t i
    | some i,some k => A.M t i k
  diag t i := by
    cases i with
    | none => rfl
    | some i => exact A.diag _ _
  low t i k h he := by
    cases i <;> cases k
    · exact (h rfl).elim
    · exact (he rfl).elim
    · exact Nat.zero_lt_succ _
    exact Nat.succ_lt_succ (A.low t _ _ (fun e => h (congrArg some e)) he)
  real i k h := by
    cases i <;> cases k
    · exact (h rfl).elim
    · simpa only [Int.cast_zero] using Centered.zero
    · exact (A.col_phase _ _ _).round
    exact A.real _ _ (fun e => h (congrArg some e))
  mul := by
    filter_upwards [A.mul,A.rc_add a j] with t ha hb
    filter_upwards [ha,hb] with s h k i v
    cases i <;> cases v <;> simp [Fintype.sum_option,h,k]

end Register

end Katznelson.Expressions
end
