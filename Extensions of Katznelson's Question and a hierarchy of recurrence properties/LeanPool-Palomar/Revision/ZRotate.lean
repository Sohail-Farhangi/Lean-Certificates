module
public import Revision.ZKernel

/-! Kernels formed from two solutions belong to the local commutant. -/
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

namespace Base
variable (Y : Base φ)

theorem rot (A : Matrix ι ι R) (h : ∀ i j, A i j ∈ Y.S) (u : ι → R) (x : R) :
    (fun i => Y.e ((A *ᵥ u) i * x)) = A *ᵥ (fun i => Y.e (u i * x)) := by
  ext i
  simp only [mulVec,dotProduct,Finset.sum_mul,map_sum,mul_assoc,Y.pull _ (h _ _)]

theorem kernel_move (hs : Stable Y H) {g : Sym R} (hg : g ∈ H) (u v : ι → R) (x : R) :
    g (Y.K u v x) = Y.K (g ∘ u) (g ∘ v) (g x) := by
  simp only [K,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply,map_sum,
    map_mul,hs g hg]

theorem localK (hs : Stable Y H) {A : Rule Y H ι} {u v : ι → R}
    (hu : u ∈ A.sol) (hv : v ∈ A.sol) : Local Y H (Y.K u v) := by
  refine ⟨Y.kernel_base _ _,fun g hg x => ?_⟩
  rw [Y.kernel_move hs hg,(hv g hg).1]
  change _ = (g ∘ u) ⬝ᵥ (fun i => Y.e ((A.a g *ᵥ v) i * g x))
  rw [Y.rot _ (A.coeff _ hg),dotProduct_mulVec,← mulVec_transpose,← (hu _ hg).2]
  rfl
end Base

end Katznelson.Lifting.Averaging.ZeroMean
end
