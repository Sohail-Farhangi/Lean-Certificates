module
public import Revision.AWCross

/-! Writing the new test explicitly as a product over polynomial columns. -/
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
def pivot (p : Col) (l : Track Z) : Move Z := ⟨p,evaluate l⟩
def direct (l : Track Z) : Track Z := l.map fun u => (push u.1,Move.embed u.2)
def inverse (p : Col) (l : Track Z) : Track Z :=
  l.map fun u => (splice p u.1,fun x => (u.2 (tail x)).bar)
def bracket (p : Col) (l : Track Z) (y : ℕ → Field Z) : Track Z :=
  direct l ++ inverse p l ++ [(splice p 0,fun x => y (x 0).1 (tail x))]

theorem ev_join (l w : Track Z) (t : ℤ) (x : Key) (a : Z.Y) :
    evaluate (l ++ w) t x a = evaluate l t x a * evaluate w t x a := by
  induction l with
  | nil => simp only [List.nil_append,start_nil,Pi.one_apply,Disk.one_apply,one_mul]
  | cons u l ih =>
    obtain ⟨q,f⟩ := u
    rw [List.cons_append,start_pair,start_pair,Pi.mul_apply,Pi.mul_apply,
      Disk.mul_apply,Disk.mul_apply,ih,mul_assoc]

theorem ev_direct (l : Track Z) (t : ℤ) (x : Key) :
    evaluate (direct l) t x = evaluate l t (tail x) := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    obtain ⟨q,f⟩ := u
    change evaluate ((push q,Move.embed f)::direct l) t x = _
    rw [start_pair,start_pair,Pi.mul_apply,Pi.mul_apply,ih]
    rfl

theorem ev_splice (p q : Col) (t : ℤ) (x : Key) :
    (splice p q x).eval t =
      (q (tail x)).eval ((x 0).2+t) +
      (-((p (tail x)).eval ((x 0).2+t)) + (p (tail x)).eval t) := by
  rw [splice,eval_add,taylor_eval,eval_sub,add_comm t,sub_eq_add_neg,add_assoc]

theorem ev_inverse (p : Col) (l : Track Z) (t : ℤ) (x : Key) (a : Z.Y) :
    evaluate (inverse p l) t x a =
      conj (evaluate l ((x 0).2+t) (tail x) (Z.R
        (-((p (tail x)).eval ((x 0).2+t)) + (p (tail x)).eval t) a)) := by
  induction l with
  | nil => simp [inverse,start_nil,Disk.one_apply]
  | cons u l ih =>
    obtain ⟨q,f⟩ := u
    change evaluate ((splice p q,fun k => (f (tail k)).bar)::inverse p l) t x a = _
    rw [start_pair,start_pair,Pi.mul_apply,Pi.mul_apply,Disk.mul_apply,Disk.mul_apply,
      ih,map_mul]
    simp only [applyCol,Disk.roll_apply,Disk.bar_apply,ev_splice]
    rw [Z.add]

end Walsh

end Katznelson.Lifting.Averaging
end
