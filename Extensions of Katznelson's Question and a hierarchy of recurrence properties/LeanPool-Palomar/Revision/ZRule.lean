module
public import Revision.ZBase

/-! Matrix rules for a family of symmetries. Requiring the transpose identity only on the sections allows partial isometries as well as genuine orthogonal cocycles. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Matrix
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R}

abbrev Sym (R : Type) [CommRing R] [Algebra ℝ R] := R ≃ₐ[ℝ] R
abbrev Acts (R : Type) [CommRing R] [Algebra ℝ R] := Set (Sym R)
def Transitive (φ : State R) (H : Acts R) :=
  ∀ x : R, (∀ g ∈ H, g x = x) → x = algebraMap ℝ R (φ.m x)

structure Rule (Y : Base φ) (H : Acts R) (ι : Type) where
  a : Sym R → Matrix ι ι R
  coeff : ∀ g ∈ H, ∀ i j, a g i j ∈ Y.S

namespace Rule
variable {Y : Base φ} {H : Acts R} {ι : Type} [Fintype ι] (A : Rule Y H ι)

def sol : Submodule ℝ (ι → R) where
  carrier := {u | ∀ g ∈ H, g ∘ u = A.a g *ᵥ u ∧ u = (A.a g)ᵀ *ᵥ (g ∘ u)}
  zero_mem' := by
    simp [show ∀ g : Sym R, g ∘ (0 : ι → R) = 0 from fun g => funext fun _ => map_zero g]
  add_mem' := by
    intro x y hx hy g hg
    have he : g ∘ (x+y) = g ∘ x + g ∘ y := funext fun _ => map_add g _ _
    exact ⟨by rw [he,mulVec_add,(hx g hg).1,(hy g hg).1],
      by rw [he,mulVec_add,← (hx g hg).2,← (hy g hg).2]⟩
  smul_mem' := by
    intro c x hx g hg
    have he : g ∘ (c • x) = c • (g ∘ x) := funext fun _ => map_smul g _ _
    exact ⟨by rw [he,mulVec_smul,(hx g hg).1],by rw [he,mulVec_smul,← (hx g hg).2]⟩

theorem inner (he : Transitive φ H) (x y : A.sol) :
    x.val ⬝ᵥ y.val = algebraMap ℝ R (φ.m (x.val ⬝ᵥ y.val)) := by
  apply he
  intro g hg
  rw [show g (x.val ⬝ᵥ y.val) = (g ∘ x.val) ⬝ᵥ (g ∘ y.val) by
    simp only [dotProduct,Function.comp_apply,map_sum,map_mul]]
  rw [(y.property g hg).1,dotProduct_mulVec,← mulVec_transpose,← (x.property g hg).2]

end Rule

end Katznelson.Lifting.Averaging.ZeroMean
end
