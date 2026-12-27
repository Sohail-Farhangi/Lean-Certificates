module
public import Revision.FData
public import Katznelson.Factor

/-! Evaluation at the chosen point maps the frame system onto the original minimal system. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Frames
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Hull Drive
variable {X Y : Type} [MetricSpace X] [TopologicalSpace Y] {T : System X} {S : System Y}

namespace Data
variable (a : Data T S)

def move (j : ℤ) (f : a.Space) : a.Space :=
  ⟨fun x => T j (f.val x),Hull.step T j * a.rep f,funext fun x =>
    congrArg (T j) (a.rep_eq f x)⟩

def run : System a.Space where
  run := a.move
  zero _ := Subtype.ext (funext fun _ => T.zero _)
  add _ _ _ := Subtype.ext (funext fun _ => T.add _ _ _)
  cont i := (continuous_pi fun x => (T.cont i).comp (a.eval_cont x)).subtype_mk _

theorem eval_onto [CompactSpace X] (h : T.Minimal) :
    Surjective (fun f : a.Space => f.val a.root) := by
  let D := Set.range (fun f : a.Space => f.val a.root)
  have hc : IsClosed D := (isCompact_range (a.eval_cont a.root)).isClosed
  intro x
  by_contra hn
  obtain ⟨i,hi⟩ := h a.o _ hc.isOpen_compl ⟨x,hn⟩
  exact hi ⟨a.frame (Hull.step T i),rfl⟩

def evalFactor [CompactSpace X] (h : T.Minimal) : Factor a.run T :=
  ⟨fun f => f.val a.root,a.eval_cont _,a.eval_onto h,fun _ _ => rfl⟩

def factor : Factor T S := ⟨a.π,a.hp,a.onto,a.commute⟩

theorem base_run (j : ℤ) (f : a.Space) : a.base (a.run j f) = S j (a.base f) :=
  a.commute _ _

end Data

end Katznelson.Lifting.Frames
end
