module
public import Revision.ZCentral

/-! Intersect a finite space with a commuting symmetric projection. -/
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

namespace Tile
variable (P : Tile Y H)

theorem cut {L : Module.End ℝ R} (h : Local Y H L) (hs : Symmetric φ L)
    (hi : ∀ x, L (L x) = L x) (hc : ∀ x, P.op (L x) = L (P.op x)) :
    ∃ Q : Tile Y H, Q.op = L.comp P.op := by
  let v := L ∘ P.u
  have hk : Y.K v v = L.comp P.op := by
    ext x
    rw [Y.new_kernel h hs,LinearMap.comp_apply]
    exact (congrArg L (hc x)).trans (hi (P.op x))
  have hf : Y.Frame v := fun i => by
    rw [hk,LinearMap.comp_apply]
    exact (congrArg L (hc _)).trans ((hi _).trans (congrArg L (P.fixed.mpr (P.entry i))))
  have hl : Local Y H (Y.K v v) := by rw [hk]; exact h.comp P.comm
  exact ⟨⟨_,inferInstance,v,hf,hl⟩,hk⟩

theorem piece (Q : Tile Y H) (hc : ∀ x, P.op (Q.op x) = Q.op (P.op x)) :
    ∃ U : Tile Y H, U.space = P.space ⊓ Q.space := by
  obtain ⟨U,hU⟩ := P.cut Q.local_op Q.symm Q.idem hc
  refine ⟨U,?_⟩
  ext x
  rw [Submodule.mem_inf,← U.fixed,← P.fixed,← Q.fixed,hU,LinearMap.comp_apply]
  constructor
  · intro hh
    exact ⟨by rw [← hh,hc,P.idem],by rw [← hh,Q.idem]⟩
  exact fun ⟨hp,hq⟩ => by rw [hp,hq]

end Tile

end Katznelson.Lifting.Averaging.ZeroMean
end
