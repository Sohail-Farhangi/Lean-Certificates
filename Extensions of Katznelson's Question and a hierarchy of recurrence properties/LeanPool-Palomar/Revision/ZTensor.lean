module
public import Revision.ZRule

/-! Tensor products of matrix rules, with both forward and transpose identities. -/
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
def tensor (A : Rule Y H ι) (B : Rule Y H κ) : Rule Y H (ι × κ) where
  a g := Matrix.of fun i j => A.a g i.1 j.1 * B.a g i.2 j.2
  coeff := fun _ hg _ _ => Y.S.mul_mem (A.coeff _ hg _ _) (B.coeff _ hg _ _)

omit [Algebra ℝ R] in
theorem expand (a u : ι → R) (b v : κ → R) :
    (a ⬝ᵥ u) * (b ⬝ᵥ v) =
      (fun i : ι × κ => a i.1 * b i.2) ⬝ᵥ (fun i => u i.1 * v i.2) := by
  simp only [dotProduct,Fintype.sum_prod_type,sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem tensor_sol {A : Rule Y H ι} {B : Rule Y H κ} {u : ι → R} {v : κ → R}
    (hu : u ∈ A.sol) (hv : v ∈ B.sol) :
    (fun i : ι × κ => u i.1 * v i.2) ∈ (tensor A B).sol := by
  intro g hg
  constructor
  · funext ⟨i,j⟩
    rw [Function.comp_apply,map_mul]
    exact (congrArg₂ (· * ·) (congrFun (hu g hg).1 i) (congrFun (hv g hg).1 j)).trans
      (expand _ _ _ _)
  funext ⟨i,j⟩
  simp only [Function.comp_apply,show g ∘ (fun i : ι × κ => u i.1 * v i.2) =
    fun i => (g ∘ u) i.1 * (g ∘ v) i.2 from funext fun _ => map_mul g _ _]
  exact (congrArg₂ (· * ·) (congrFun (hu g hg).2 i) (congrFun (hv g hg).2 j)).trans
    (expand _ _ _ _)
end Rule

end Katznelson.Lifting.Averaging.ZeroMean
end
