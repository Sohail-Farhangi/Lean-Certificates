module
public import Revision.GRep

/-! Finite direct sums keep all previously named entries. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Register

def merge (A B : Register) : Register where
  I := A.I ⊕ B.I
  fin := inferInstance
  wt := Sum.elim A.wt B.wt
  M t
    | .inl i,.inl j => A.M t i j
    | .inr i,.inr j => B.M t i j
    | _,_ => 0
  diag t i := by
    cases i
    · exact A.diag _ _
    · exact B.diag _ _
  low t i j h e := by
    cases i <;> cases j
    · exact A.low _ _ _ (fun a => h (congrArg Sum.inl a)) e
    · exact (e rfl).elim
    · exact (e rfl).elim
    exact B.low _ _ _ (fun a => h (congrArg Sum.inr a)) e
  real i j h := by
    cases i <;> cases j
    · exact A.real _ _ (fun a => h (congrArg Sum.inl a))
    · simpa only [Int.cast_zero] using Centered.zero
    · simpa only [Int.cast_zero] using Centered.zero
    exact B.real _ _ (fun a => h (congrArg Sum.inr a))
  mul := by
    filter_upwards [A.mul,B.mul] with t ha hb
    filter_upwards [ha,hb] with s h k i v
    cases i <;> cases v <;> simp [Fintype.sum_sum_type,h,k]

def Under (A B : Register) :=
  ∃ u : A.I → B.I, Injective u ∧ ∀ t i j, B.M t (u i) (u j) = A.M t i j

theorem left (A B : Register) : A.Under (A.merge B) :=
  ⟨Sum.inl,Sum.inl_injective,fun _ _ _ => rfl⟩
theorem right (A B : Register) : B.Under (A.merge B) :=
  ⟨Sum.inr,Sum.inr_injective,fun _ _ _ => rfl⟩

end Register

end Katznelson.Expressions
end
