module
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Algebra.Group.Basic

/-! The assertion uses only Mathlib. There are no dummy proofs. -/
@[expose] public section
namespace Katznelson.Submission
open TopologicalSpace

def GlasnerProblem : Prop :=
    ∃ (G : Type) (_ : TopologicalSpace G) (_ : Group G), IsTopologicalGroup G ∧
      PolishSpace G ∧ (∀ x y : G, x*y = y*x) ∧
      (∀ χ : G →* Circle, Continuous χ → χ = 1) ∧
      ∃ g : G, DenseRange (fun n : ℤ => g ^ n) ∧
        ∃ (X : Type) (_ : TopologicalSpace X), Nonempty X ∧ CompactSpace X ∧
          MetrizableSpace X ∧ ∃ a : G → X → X, Continuous (Function.uncurry a) ∧
            (∀ x, a 1 x = x) ∧ (∀ h k x, a (h*k) x = a h (a k x)) ∧
            ∀ x, a g x ≠ x

end Katznelson.Submission
