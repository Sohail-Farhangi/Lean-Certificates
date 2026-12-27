module
public import Revision.ZOUnit
public import Revision.ZODifference

/-! A uniform return estimate for all members of the array. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Rotate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] {V : Times}
theorem uniform (hv : Windows V) (v : Pair → E)
    (h : ∀ i j, ⟪v i,v j⟫ = ⟪v (i+b 1),v (j+b 1)⟫) :
    ∃ (n : ℕ → ℕ) (c : ℕ → ℝ), (∀ i, (n i : ℤ) ∈ V i) ∧ Tendsto c atTop (𝓝 0) ∧
      ∀ i a, ‖v (a + b (n i + 1)) - v a‖^2 ≤ c i * ‖v a‖^2 := by
  obtain ⟨g,hg⟩ := isometry v h
  obtain ⟨n,hn,ht⟩ := return_op hv g
  refine ⟨n,fun i => ‖(g : Field v →L[ℝ] Field v)^(n i+1) - 1‖^2,hn,?_,?_⟩
  · simpa using ((ht.sub_const 1).norm.pow 2)
  intro i a
  simpa only [Nat.cast_succ] using estimate v g hg (n i+1) a
end Rotate

end Katznelson.Lifting.Averaging.ZeroMean
end
