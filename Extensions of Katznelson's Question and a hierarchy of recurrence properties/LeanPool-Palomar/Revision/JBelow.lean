module
public import Revision.JRun

/-! Nest quotients and transfer distality to every factor by evaluating Ellis elements. -/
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


def refines (B : Kin T) := ∀ x y, A.r x y → B.r x y

def toCoarse {B : Kin T} (hle : A.refines B) : Factor A.run B.run where
  f := Quotient.lift B.send (fun x y h => (B.same x y).mpr (hle x y h))
  cont := A.quotient.continuous_iff.mpr B.cont
  onto v := by obtain ⟨x,rfl⟩ := B.onto v; exact ⟨A.send x,rfl⟩
  intertwine _ v := by obtain ⟨x,rfl⟩ := A.onto v; rfl

theorem distal (h : T.Minimal) : Drive.Distal A.run := by
  have := A.haus h
  intro u v w hw
  obtain ⟨x,rfl⟩ := A.onto u
  obtain ⟨y,rfl⟩ := A.onto v
  let f := fun p : E T => (A.send (p.val x),A.send (p.val y))
  have hf : Continuous f :=
    (A.cont.comp (ellis_eval T x)).prodMk (A.cont.comp (ellis_eval T y))
  obtain ⟨p,hp⟩ := closure_minimal (t:=Set.range f)
    (by rintro _ ⟨i,rfl⟩; exact ⟨Hull.step T i,rfl⟩) (isCompact_range hf).isClosed hw
  have he : A.send (p.val x) = A.send (p.val y) :=
    (congrArg Prod.fst hp).trans (congrArg Prod.snd hp).symm
  exact (A.same _ _).mpr ((A.transport_iff p x y).mp ((A.same _ _).mp he))

end Kin

end Katznelson.Hull
end
