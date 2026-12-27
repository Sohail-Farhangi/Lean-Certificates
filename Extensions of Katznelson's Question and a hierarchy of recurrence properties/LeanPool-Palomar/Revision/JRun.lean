module
public import Revision.JQuot

/-! Induced minimal compact metric factors. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X}
  [Fact (Drive.Distal T)]
namespace Kin
variable (A : Kin T)

def run : System A.Out where
  run i := Quotient.map (T i) (fun x y => A.keep i x y)
  zero x := by obtain ⟨u,rfl⟩ := A.onto x; exact congrArg A.send (T.zero u)
  add i j x := by obtain ⟨u,rfl⟩ := A.onto x; exact congrArg A.send (T.add i j u)
  cont i := A.quotient.continuous_iff.mpr (A.cont.comp (T.cont i))

def factor : Factor T A.run := ⟨A.send,A.cont,A.onto,fun _ _ => rfl⟩

end Kin

end Katznelson.Hull
end
