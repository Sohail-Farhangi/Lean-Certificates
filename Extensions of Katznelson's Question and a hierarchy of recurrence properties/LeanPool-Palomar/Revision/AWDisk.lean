module
public import Revision.AWNear

/-! Complex signals bounded in the unit disk. Products, conjugation, and all translates stay in the disk. -/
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

structure Disk (Z : Process) where
  val : Z.Y → ℂ
  meas : Measurable val
  bd : ∀ y, ‖val y‖ ≤ 1

variable {Z : Process}
namespace Disk
instance : CoeFun (Disk Z) fun _ => Z.Y → ℂ := ⟨Disk.val⟩
def sig (f : Disk Z) : Signal Z := ⟨f.val,f.meas,1,f.bd⟩
def vec (f : Disk Z) : Space Z := f.sig.vec

instance : One (Disk Z) := ⟨⟨fun _ => 1,measurable_const,fun _ => le_of_eq norm_one⟩⟩

instance : Mul (Disk Z) where
  mul f g := ⟨fun y => f y * g y,f.meas.mul g.meas,fun y => by
    rw [norm_mul]
    exact (mul_le_mul (f.bd _) (g.bd _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)⟩

def bar (f : Disk Z) : Disk Z :=
  ⟨fun y => conj (f y),f.sig.bar.meas,fun y => by simpa only [Complex.norm_conj] using f.bd y⟩

def roll (f : Disk Z) (j : ℤ) : Disk Z :=
  ⟨fun y => f (Z.R j y),(f.sig.turn j).meas,fun _ => f.bd _⟩

theorem one_apply (y : Z.Y) : (1 : Disk Z) y = 1 := rfl
theorem mul_apply (f g : Disk Z) (y : Z.Y) : (f*g) y = f y * g y := rfl
theorem bar_apply (f : Disk Z) (y : Z.Y) : f.bar y = conj (f y) := rfl
theorem roll_apply (f : Disk Z) (t : ℤ) (y : Z.Y) : (f.roll t) y = f (Z.R t y) := rfl

@[ext] theorem ext {f g : Disk Z} (h : ∀ y, f y = g y) : f = g := by
  cases f; cases g; congr; exact funext h

theorem roll_pair (f g : Disk Z) (j : ℤ) :
    (f*g).roll j = f.roll j * g.roll j := rfl

theorem roll_add (f : Disk Z) (i j : ℤ) :
    (f.roll i).roll j = f.roll (i+j) :=
  ext fun _ => by rw [roll_apply,roll_apply,roll_apply,Z.add]

end Disk
end Walsh

end Katznelson.Lifting.Averaging
end
