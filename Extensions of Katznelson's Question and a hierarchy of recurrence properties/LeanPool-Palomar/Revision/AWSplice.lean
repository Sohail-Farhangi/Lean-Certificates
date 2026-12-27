module
public import Revision.AWNear

/-! A bracket in the enlarged group uses the hidden shift in the new variable. -/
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
variable {F G : Set Col} {p q a : Col} {d : ℕ}
def center (p : Col) : Col := fun x => p x - C ((p x).eval 0)

def splice (p q : Col) : Col := fun x =>
  taylor (x 0).2 (q (tail x) - p (tail x)) + p (tail x)

theorem centered (p : Col) : Normal (center p) := by
  intro x; simp [center]

theorem normal_zero : Normal 0 := by intro x; simp

theorem center_of_normal (hp : Normal p) : center p = p := by
  funext x; simp [center,hp x]

theorem lower (p q : Col) (d : ℕ) (h : Near (d+1) q p) :
    Near d (center (splice p q)) (push q) := by
  intro x
  have e : center (splice p q) x - push q x =
      (taylor (x 0).2 (q (tail x) - p (tail x)) - (q (tail x) - p (tail x))) -
          C ((splice p q x).eval 0) := by
    unfold center push
    simp only [Function.comp_apply,splice]; abel
  rw [e]
  exact minus (difference (h (tail x)) _) (by simp)

theorem centered_small (p : Col) (h : ∀ x, (p x).natDegree ≤ d) : Near d (center p) 0 := by
  intro x
  rw [Pi.zero_apply,sub_zero]
  exact minus (h x) (by simp)

end Walsh

end Katznelson.Lifting.Averaging
end
