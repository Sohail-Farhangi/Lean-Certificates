module
public import Revision.GRep

/-! Products use the tensor representation with the sum filtration. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Register

def tensor (A B : Register) : Register where
  I := A.I × B.I
  fin := inferInstance
  wt i := A.wt i.1 + B.wt i.2
  M t i j := A.M t i.1 j.1 * B.M t i.2 j.2
  diag t i := by simp [A.diag,B.diag]
  low t i j h h' := by
    have ha := left_ne_zero_of_mul h'
    have hb := right_ne_zero_of_mul h'
    by_cases he : i.1 = j.1
    · have hh := B.low t _ _ (fun k => h (Prod.ext he k)) hb
      rw [he]; omega
    have hh := A.low t _ _ he ha
    by_cases hk : i.2 = j.2
    · rw [hk]; omega
    have := B.low t _ _ hk hb
    omega
  real i j h := by
    simp only [Int.cast_mul]
    by_cases ha : i.1 = j.1
    · simp only [ha,A.diag,Int.cast_one,one_mul]
      exact B.real _ _ (fun k => h (Prod.ext ha k))
    by_cases hb : i.2 = j.2
    · simp only [hb,B.diag,Int.cast_one,mul_one]
      exact A.real _ _ ha
    exact (A.real _ _ ha).mul (B.real _ _ hb)
  mul := by
    filter_upwards [A.mul,B.mul] with t ha hb
    filter_upwards [ha,hb] with s h k i j
    rw [h,k,Finset.sum_mul_sum,Fintype.sum_prod_type]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

end Register

end Katznelson.Expressions
end
