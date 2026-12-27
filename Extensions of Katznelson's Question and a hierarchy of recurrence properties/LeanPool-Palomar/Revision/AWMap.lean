module
public import Revision.AWTrack

/-! Separate a pivot from the remaining product. The adjoint acts on the entire product before averaging. -/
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

structure Move (Z : Process) where
  p : Col
  a : ℤ → Field Z

namespace Move
variable (L : Move Z)

def forward (t : ℤ) (f : Field Z) : Field Z := L.a t * applyCol L.p t f
def back (t : ℤ) (f : Field Z) : Field Z := fun x =>
  (((L.a t x).bar) * f x).roll (-((L.p x).eval t))

theorem dual (M : Mean Key) (t : ℤ) (f g : Field Z) :
    gram M (L.forward t f) g = gram M f (L.back t g) :=
  congrArg M.E (funext fun _ => Disk.adjoint _ _ _ _)

def starAvg (α : Weight) (g : Field Z) := blend α (fun t => L.back t g)
def starGap (α β : Weight) (g : Field Z) := split (L.starAvg α g) (L.starAvg β g)
def gap (α β : Weight) (f : Field Z) := diff (fun t => L.forward t f) α β

theorem dual_avg (M : Mean Key) (α : Weight) (f g : Field Z) :
    gram M (L.starAvg α g) f = gram M (blend α (fun t => L.forward t f)) g := by
  rw [starAvg,gram_blend,gram_blend]
  exact congrArg α.avg (funext fun _ => (gram_symm _ _ _).trans (L.dual _ _ _ _).symm)

theorem dual_gap (M : Mean Key) (α β : Weight) (f g : Field Z) :
    gram M (L.starGap α β g) f = gram M (L.gap α β f) g := by
  rw [starGap,gram_split,dual_avg,dual_avg,gap,diff,gram_split]

end Move
end Walsh

end Katznelson.Lifting.Averaging
end
