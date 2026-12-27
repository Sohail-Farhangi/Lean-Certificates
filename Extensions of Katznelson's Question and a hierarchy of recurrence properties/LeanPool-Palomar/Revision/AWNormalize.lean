module
public import Revision.AWBracket

/-! Exact identification of the lifted product and normalization by absorbing constant terms. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree Clock
open scoped ComplexConjugate
namespace Walsh
variable {Z : Process} {M : Mean Key}

theorem bracket_correct (p : Col) (l : Track Z) (y : ℕ → Field Z) :
    evaluate (bracket p l y) = (pivot p l).aux y := by
  funext t x
  apply Disk.ext; intro a
  rw [bracket,ev_join,ev_join,ev_direct,ev_inverse,start_pair,start_nil]
  simp only [Pi.mul_apply,Pi.one_apply,Disk.mul_apply,Disk.one_apply,mul_one,
    Move.aux,pivot,Move.forward,Move.back,applyCol,Disk.roll_apply,Disk.bar_apply,
    ev_splice,Pi.zero_apply,eval_zero,zero_add,← Z.add]
  rw [mul_assoc]

def correct (q : Col) (f : Field Z) : Field Z :=
  fun x => (f x).roll ((q x).eval 0)

def normalized (l : Track Z) : Track Z := l.map fun u => (center u.1,correct u.1 u.2)

theorem norm_eval (l : Track Z) : evaluate (normalized l) = evaluate l := by
  funext t
  induction l with
  | nil => rfl
  | cons u l ih =>
    obtain ⟨q,f⟩ := u
    change evaluate ((center q,correct q f)::normalized l) t = _
    rw [start_pair,start_pair,ih]
    have he : applyCol (center q) t (correct q f) = applyCol q t f := by
      funext x
      simp only [applyCol,correct,Disk.roll_add,center,eval_sub,eval_C,add_sub_cancel]
    rw [he]
end Walsh

end Katznelson.Lifting.Averaging
end
