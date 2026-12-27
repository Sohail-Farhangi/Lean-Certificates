module
public import Revision.ACWindow

/-! An ultrametric on polynomial families with hidden indices. The extra slot records the averaging interval and its point. -/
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

abbrev Key := ℕ → ℕ × ℤ
abbrev Col := Key → Poly

def tail (x : Key) : Key := fun j => x (j+1)
def push (p : Col) : Col := p ∘ tail

def Near (d : ℕ) (a b : Col) := ∀ k, (a k - b k).natDegree ≤ d

variable {a b c : Col} {d k : ℕ}
theorem Near.refl (d : ℕ) (a : Col) : Near d a a := by
  intro x
  simp

theorem Near.symm (h : Near d a b) : Near d b a := by
  intro x
  rw [← neg_sub,natDegree_neg]
  exact h x

theorem Near.trans (h : Near d a b) (h' : Near d b c) : Near d a c := by
  intro x
  rw [← sub_add_sub_cancel (a x) (b x) (c x)]
  exact (natDegree_add_le _ _).trans (max_le (h x) (h' x))

theorem Near.up (h : Near d a b) (hd : d ≤ k) : Near k a b :=
  fun x => (h x).trans hd

theorem Near.push (h : Near d a b) : Near d (push a) (push b) :=
  fun x => h (tail x)

theorem pull (h : Near d (push a) (push b)) : Near d a b := by
  intro x
  let t : Key := fun i => x (i-1)
  have he : tail t = x := by funext j; simp [tail,t]
  simpa only [push,Function.comp_apply,he] using h t

theorem push_zero : push 0 = 0 := rfl

def Normal (a : Col) := ∀ x, (a x).eval 0 = 0

theorem equal (ha : Normal a) (hb : Normal b) (h : Near 0 a b) : a = b := by
  funext x
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (h x))
  have hz := congrArg (Polynomial.eval (0:ℤ)) he
  simp only [eval_sub,ha x,hb x,sub_zero,eval_C] at hz
  rw [← hz,map_zero] at he
  exact sub_eq_zero.mp he

end Walsh

end Katznelson.Lifting.Averaging
end
