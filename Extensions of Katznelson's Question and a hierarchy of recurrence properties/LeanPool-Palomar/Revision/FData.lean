module
public import Revision.VPreserve
public import Revision.Group

/-! Frames on a chosen fiber: limits of iterates preserve fibers and relative distances. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Frames
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Hull Drive
variable {X Y : Type} [MetricSpace X] [TopologicalSpace Y] {T : System X} {S : System Y}

structure Data (T : System X) (S : System Y) where
  π : X → Y
  hp : Continuous π
  onto : Surjective π
  commute : ∀ i x, π (T i x) = S i (π x)
  d : X → X → ℝ
  hd : RelativeMetric T π d
  o : X

namespace Data
variable (a : Data T S)
abbrev Fiber := {x : X // a.π x = a.π a.o}
def root : a.Fiber := ⟨a.o,rfl⟩
def shape (p : E T) (x : a.Fiber) : X := p.val x
abbrev Space := Set.range a.shape
def frame (p : E T) : a.Space := ⟨a.shape p,p,rfl⟩
def rep (f : a.Space) : E T := f.property.choose
def base (f : a.Space) : Y := a.π (f.val a.root)

theorem rep_eq (f : a.Space) (x : a.Fiber) : (a.rep f).val x = f.val x :=
  congrFun f.property.choose_spec x

theorem eval_cont (x : a.Fiber) : Continuous fun f : a.Space => f.val x :=
  (continuous_apply x).comp continuous_subtype_val
theorem base_cont : Continuous a.base := a.hp.comp (a.eval_cont _)
theorem shape_cont : Continuous a.shape :=
  continuous_pi fun _ => (continuous_apply _).comp (em T).continuous

instance [CompactSpace X] : CompactSpace a.Space :=
  isCompact_iff_compactSpace.mp (isCompact_range a.shape_cont)

variable [T2Space Y]

instance [CompactSpace X] : CompactSpace a.Fiber :=
  isCompact_iff_compactSpace.mp (isClosed_eq a.hp continuous_const).isCompact

theorem same (p : E T) {x y : X} (h : a.π x = a.π y) :
    a.π (p.val x) = a.π (p.val y) := by
  apply closure_minimal (s:=Set.range T.run)
    (t:={f : X → X | a.π (f x) = a.π (f y)}) _ (isClosed_eq
      (a.hp.comp (continuous_apply x)) (a.hp.comp (continuous_apply y))) p.mem
  rintro _ ⟨j,rfl⟩
  change a.π (T j x) = a.π (T j y)
  rw [a.commute,a.commute,h]

theorem above (f : a.Space) (x : a.Fiber) : a.π (f.val x) = a.base f := by
  unfold base
  rw [← a.rep_eq,← a.rep_eq]
  exact a.same _ x.property

theorem keeps (f : a.Space) (x y : a.Fiber) : a.d (f.val x) (f.val y) = a.d x y := by
  rw [← a.rep_eq,← a.rep_eq]
  exact fiber_dist a.hp a.commute a.hd _ (x.property.trans y.property.symm)

end Data

end Katznelson.Lifting.Frames
end
