module
public import Revision.ZTile

/-! Every symmetry preserving a Parseval module induces a partial matrix rule on a frame of generators. -/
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
omit [Fintype ι] in
theorem matrix (u : ι → R) (v : κ → R) (i : ι) :
    (Y.cov u v *ᵥ v) i = Y.K v v (u i) := by
  simp only [mulVec,dotProduct,cov_entry,K,LinearMap.coe_mk,AddHom.coe_mk]
  exact sum_congr rfl fun j _ => by rw [mul_comm (u i),mul_comm (v j) (Y.e _)]

omit [Fintype ι] [Fintype κ] in
theorem transpose_cov (u : ι → R) (v : κ → R) : (Y.cov u v)ᵀ = Y.cov v u := by
  ext i j; rw [transpose_apply,cov_entry,cov_entry,mul_comm]

theorem recover {u : ι → R} (h : Y.Frame u) (hs : Stable Y H)
    (hl : Local Y H (Y.K u u)) : ∃ A : Rule Y H ι, u ∈ A.sol := by
  let A : Rule Y H ι := ⟨fun g => Y.cov (g ∘ u) u,fun _ _ _ _ => Y.mem _⟩
  refine ⟨A,fun g hg => ?_⟩
  constructor
  · funext i
    change g (u i) = (Y.cov (g ∘ u) u *ᵥ u) i
    rw [Y.matrix,Function.comp_apply,hl.2 _ hg,h i]
  funext i
  change u i = ((Y.cov (g ∘ u) u)ᵀ *ᵥ (g ∘ u)) i
  rw [Y.transpose_cov,Y.matrix]
  obtain ⟨x,hx⟩ := g.surjective (u i)
  rw [← hx,← Y.kernel_move hs hg,← hl.2 _ hg,hx,h i]

end Base

end Katznelson.Lifting.Averaging.ZeroMean
end
