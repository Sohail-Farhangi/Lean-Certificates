module
public import Revision.ZPack

/-! Combining rules on two, possibly differently sized, tuples. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Matrix
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R} {Y : Base φ} {H : Acts R}
variable {ι κ : Type} [Fintype ι] [Fintype κ]
namespace Rule
def both (A : Rule Y H ι) (B : Rule Y H κ) : Rule Y H (ι ⊕ κ) where
  a g := fromBlocks (A.a g) 0 0 (B.a g)
  coeff := by
    rintro g hg (i|i) (j|j)
    · exact A.coeff g hg _ _
    · exact Y.S.zero_mem
    · exact Y.S.zero_mem
    exact B.coeff g hg _ _

theorem both_sol {A : Rule Y H ι} {B : Rule Y H κ} {u : ι → R} {v : κ → R}
    (hu : u ∈ A.sol) (hv : v ∈ B.sol) : Sum.elim u v ∈ (both A B).sol := by
  intro g hg
  have h : g ∘ Sum.elim u v = Sum.elim (g ∘ u) (g ∘ v) := by
    funext i; cases i <;> rfl
  rw [h]
  constructor
  · simp only [both,fromBlocks_mulVec,zero_mulVec,zero_add,add_zero]
    exact congrArg₂ Sum.elim (hu g hg).1 (hv g hg).1
  simp only [both,fromBlocks_transpose,transpose_zero,fromBlocks_mulVec,zero_mulVec,
    zero_add,add_zero]
  exact congrArg₂ Sum.elim (hu g hg).2 (hv g hg).2
end Rule

end Katznelson.Lifting.Averaging.ZeroMean
end
