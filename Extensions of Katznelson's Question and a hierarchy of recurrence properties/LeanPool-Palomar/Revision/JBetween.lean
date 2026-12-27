module
public import Revision.JFine

/-! The map between the new factor and the previous factor, and representative formulas. -/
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

namespace Gauge
variable {A} (g : A.Gauge)

def between : g.fine.Out → A.Out :=
  Quotient.lift A.send (fun _ _ h => (A.same _ _).mpr h.1)

omit [CompactSpace X] [Fact (Drive.Distal T)] in
theorem between_mk (x : X) : g.between (g.fine.send x) = A.send x := rfl

def factor : Factor g.fine.run A.run where
  f := g.between
  cont := g.fine.quotient.continuous_iff.mpr A.cont
  onto := fun z => by obtain ⟨x,rfl⟩ := A.onto z; exact ⟨g.fine.send x,rfl⟩
  intertwine _ z := by obtain ⟨x,rfl⟩ := g.fine.onto z; rfl

def rep (x : g.fine.Out) := (g.fine.onto x).choose
def metric (x y : g.fine.Out) := g.d (g.rep x) (g.rep y)

omit [CompactSpace X] [Fact (Drive.Distal T)] in
theorem back (x : g.fine.Out) : g.fine.send (g.rep x) = x :=
  (g.fine.onto x).choose_spec

omit [CompactSpace X] [Fact (Drive.Distal T)] in
theorem formula {x y : X} (h : A.r x y) :
    g.metric (g.fine.send x) (g.fine.send y) = g.d x y :=
  (g.same_cost h ((g.fine.same _ _).mp (g.back _).symm)
    ((g.fine.same _ _).mp (g.back _).symm)).symm

end Gauge

end Kin

end Katznelson.Hull
end
