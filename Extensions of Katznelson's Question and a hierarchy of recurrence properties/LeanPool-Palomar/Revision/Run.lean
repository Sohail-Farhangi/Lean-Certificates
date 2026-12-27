module
public import Revision.SqBlock

/-! The successive corrections agree with all prescribed values already reached. -/
@[expose] public section
noncomputable section
namespace Katznelson.Square
open Finset
open Set TopologicalSpace Filter Topology Function MeasureTheory
open scoped NNReal ENNReal


def halfTurn : Torus := ((1/2:ℝ) : Torus)
def residue (a : Plane) (G : C(Torus,ℝ)) (n : ℕ) :=
  halfTurn - n • a.2 - (G (n • a.1) : Torus)

structure Run (a : Plane) where
  F : ℕ → C(Torus,ℝ)
  g : ℕ → C(Torus,ℝ)
  base : F 0 = 0
  next : ∀ j, F (j+1) = F j + g j
  fix : ∀ j, Fixes a j (residue a (F j)) (g j)

variable {a : Plane} (R : Run a)


theorem Run.partial_eq (x : Torus) (j : ℕ) :
    ∑ i ∈ Finset.range j, R.g i x = R.F j x := by
  induction j with
  | zero => simp [R.base]
  | succ k ih => rw [Finset.sum_range_succ,ih,R.next,ContinuousMap.add_apply]

end Katznelson.Square
end
