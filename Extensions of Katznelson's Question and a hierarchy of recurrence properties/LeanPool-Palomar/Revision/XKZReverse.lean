module
public import Revision.XKZLaw
public import Revision.WAverage

/-! Use the same ergodic probability in both time directions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence.Kriz
open Finset
open Filter Topology Function
open TopologicalSpace

open MeasureTheory Lifting.Generic
open scoped BoundedContinuousFunction
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : ProbabilityMeasure X} {T : System X}

def back (T : System X) : System X where
  run j := T (-j)
  zero x := by simpa using T.zero x
  add i j x := by rw [neg_add,T.add]
  cont j := T.cont _

omit [BorelSpace X] in
theorem reverse_law (h : T.ErgodicLaw μ) : (back T).ErgodicLaw μ := by
  refine ⟨fun j => h.1 (-j),fun F hf hinv => h.2 F hf (fun j => ?_)⟩
  simpa only [back,neg_neg] using hinv (-j)

theorem two_sides [CompactSpace X] (h : T.ErgodicLaw μ) (g : X →ᵇ ℝ) :
    ∃ x : X, Tendsto (avg T g x) atTop (𝓝 (∫ y, g y ∂(μ:Measure X))) ∧
      Tendsto (avg (back T) g x) atTop (𝓝 (∫ y, g y ∂(μ:Measure X))) :=
  ((scalar T g g.continuous h).and (scalar (back T) g g.continuous (reverse_law h))).exists

end Katznelson.Correspondence.Kriz
end
