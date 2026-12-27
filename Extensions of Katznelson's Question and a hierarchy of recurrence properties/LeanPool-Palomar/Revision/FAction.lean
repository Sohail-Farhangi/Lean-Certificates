module
public import Revision.FData

/-! Precomposition by a return of the original fiber acts on frames. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Frames
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Hull Drive
variable {X Y : Type} [MetricSpace X] [TopologicalSpace Y] {T : System X} {S : System Y}

namespace Data
variable (a : Data T S) [T2Space Y]

abbrev Keys := {f : a.Space // a.base f = a.π a.o}

def key (k : a.Keys) (x : a.Fiber) : a.Fiber :=
  ⟨k.val.val x,(a.above _ _).trans k.property⟩

def act (k : a.Keys) (f : a.Space) : a.Space :=
  ⟨fun x => f.val (a.key k x), (a.rep f)*(a.rep k.val), by
    ext1 x
    change (a.rep f).val ((a.rep k.val).val x) = _
    rw [a.rep_eq]
    exact a.rep_eq f (a.key k x)⟩

theorem act_base (k : a.Keys) (f : a.Space) : a.base (a.act k f) = a.base f :=
  a.above f (a.key k a.root)

def unit : a.Keys := ⟨a.frame 1,rfl⟩
def times (k l : a.Keys) : a.Keys := ⟨a.act l k.val,(a.act_base l k.val).trans k.property⟩

variable [CompactSpace X] [Fact (Distal T)]

omit [CompactSpace X] in
theorem free (f : a.Space) : Injective fun k => a.act k f := by
  intro k l h
  apply Subtype.ext
  apply Subtype.ext
  ext1 x
  apply inject T (a.rep f).mem Fact.out
  exact (a.rep_eq f (a.key k x)).trans
    ((congrArg (fun u : a.Space => u.val x) h).trans (a.rep_eq f (a.key l x)).symm)

theorem transport (f g : a.Space) (h : a.base f = a.base g) :
    ∃ k, a.act k f = g := by
  let p := (a.rep f)⁻¹ * a.rep g
  have hp (x : a.Fiber) : (a.rep f).val (p.val x) = g.val x := by
    change (a.rep f * p).val x = _
    rw [show a.rep f * p = a.rep g from mul_inv_cancel_left _ _]
    exact a.rep_eq g x
  have he : a.base (a.frame p) = a.π a.o := by
    have hx : a.π ((a.rep f).val (p.val a.root)) = a.π ((a.rep f).val a.root) := by
      rw [hp,a.rep_eq]
      exact h.symm
    have hy := a.same (a.rep f)⁻¹ hx
    change a.π (((a.rep f)⁻¹ * a.rep f).val (p.val a.root)) =
      a.π (((a.rep f)⁻¹ * a.rep f).val a.root) at hy
    rw [inv_mul_cancel] at hy
    exact hy
  let k : a.Keys := ⟨a.frame p,he⟩
  exact ⟨k,Subtype.ext (funext fun x => (a.rep_eq f (a.key k x)).symm.trans (hp x))⟩

end Data

end Katznelson.Lifting.Frames
end
