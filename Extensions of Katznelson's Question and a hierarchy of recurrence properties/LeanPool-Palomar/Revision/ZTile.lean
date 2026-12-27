module
public import Revision.ZNormalize

/-! A finite relative space invariant under the indicated symmetries. The projection is part of the data, with a Parseval realization. -/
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

structure Tile (Y : Base φ) (H : Acts R) where
  I : Type
  finite : Fintype I
  u : I → R
  frame : Y.Frame u
  comm : Local Y H (Y.K u u)

attribute [instance] Tile.finite
namespace Tile
variable (P : Tile Y H)
def space := Y.block P.u
def op : Module.End ℝ R := Y.K P.u P.u
theorem local_op : Local Y H P.op := P.comm
theorem symm : Symmetric φ P.op := Y.swap _ _
theorem mem (x : R) : P.op x ∈ P.space := Y.in_K _ _ _
theorem fixed {x : R} : P.op x = x ↔ x ∈ P.space := Y.fixed_frame P.frame
theorem idem (x : R) : P.op (P.op x) = P.op x := P.fixed.mpr (P.mem x)
theorem entry (i : P.I) : P.u i ∈ P.space := Y.in_block P.u i
theorem overSpace : Over Y P.space := Y.over_block _
theorem le {W : Submodule ℝ R} (hw : Over Y W) (h : ∀ i, P.u i ∈ W) :
    P.space ≤ W := Y.block_le hw h

theorem move {g : Sym R} (hg : g ∈ H) (x : R) (hx : x ∈ P.space) :
    g x ∈ P.space :=
  P.fixed.mp ((P.comm.2 _ hg x).trans (congrArg g (P.fixed.mpr hx)))

theorem of_rule (he : Transitive φ H) (hs : Stable Y H)
    {A : Rule Y H ι} {v : ι → R} (hv : v ∈ A.sol) :
    ∃ Q : Tile Y H, Q.space = Y.block v := by
  obtain ⟨u,hu,hf,h⟩ := Rule.normalize he hs hv
  exact ⟨⟨ι,inferInstance,u,hf,Y.localK hs hu hu⟩,h⟩

end Tile

end Katznelson.Lifting.Averaging.ZeroMean
end
