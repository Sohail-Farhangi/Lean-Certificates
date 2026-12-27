module
public import Revision.ZTile
public import Mathlib.Data.Matrix.Block

/-! Block-diagonal combination of finitely many rules and solutions. -/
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
variable {J : Type} [Fintype J] [DecidableEq J]

omit [Fintype ι] [Fintype J] in
def pack (A : J → Rule Y H ι) : Rule Y H (ι × J) where
  a g := Matrix.blockDiagonal fun j => (A j).a g
  coeff := by
    rintro g hg ⟨i,j⟩ ⟨l,m⟩
    rw [Matrix.blockDiagonal_apply]
    split
    · apply Rule.coeff _ _ hg
    exact Y.S.zero_mem

omit [Algebra ℝ R] in
theorem bmul (A : J → Matrix ι ι R) (f : ι × J → R) (i : ι) (j : J) :
    (Matrix.blockDiagonal A *ᵥ f) (i,j) = (A j *ᵥ fun k => f (k,j)) i := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.blockDiagonal_apply,
    ite_mul]

theorem pack_sol {A : J → Rule Y H ι} {u : J → ι → R} (hu : ∀ j, u j ∈ (A j).sol) :
    (fun l : ι × J => u l.2 l.1) ∈ (pack A).sol := by
  intro g hg
  constructor
  · funext ⟨i,j⟩; rw [pack,bmul]; exact congrFun ((hu j g hg).1) i
  funext ⟨i,j⟩
  rw [pack,blockDiagonal_transpose,bmul]
  exact congrFun ((hu j g hg).2) i
end Rule

end Katznelson.Lifting.Averaging.ZeroMean
end
