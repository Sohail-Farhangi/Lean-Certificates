module
public import Revision.ZSum
public import Revision.ZTranslate
public import Revision.ZRecover

/-! Letters are bounded functions in finite-rank relative modules. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R} {Y : Base φ} {H : Acts R}
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {H' : Acts R} {g : Sym R}
def Letter (Y : Base φ) (H : Acts R) (x : R) := ∃ P : Tile Y H, x ∈ P.space

namespace Letter
variable {x y : R}
theorem shift (hx : Letter Y H x) (h : Respect Y g) (ht : Transports g H H') :
    Letter Y H' (g x) := by
  obtain ⟨P,hp⟩ := hx
  exact ⟨P.shift h ht,(P.shift_mem h ht x).mpr hp⟩

theorem from_base (hs : Stable Y H) (hx : x ∈ Y.S) : Letter Y H x := by
  let v : Unit → R := fun _ => 1
  have h (x : R) : Y.K v v x = Y.e x := by
    simp [Base.K,v]
  have hf : Y.Frame v := by
    intro i; rw [h]; exact Y.fix _ Y.S.one_mem
  have hl : Local Y H (Y.K v v) := by
    rw [show Y.K v v = Y.e from LinearMap.ext h]
    exact ⟨Y.pull, fun g hg z => (hs g hg z).symm⟩
  exact ⟨⟨_,inferInstance,v,hf,hl⟩,(Y.fixed_frame hf).mp ((h x).trans (Y.fix x hx))⟩

theorem shared (he : Transitive φ H) (hs : Stable Y H) (hx : Letter Y H x)
    (hy : Letter Y H y) : ∃ P : Tile Y H, x ∈ P.space ∧ y ∈ P.space := by
  obtain ⟨U,hu⟩ := hx
  obtain ⟨V,hv⟩ := hy
  obtain ⟨A,ha⟩ := Y.recover U.frame hs U.comm
  obtain ⟨B,hb⟩ := Y.recover V.frame hs V.comm
  obtain ⟨P,hp⟩ := Tile.of_rule he hs (Rule.both_sol ha hb)
  refine ⟨P,U.le P.overSpace (fun i => ?_) hu,V.le P.overSpace (fun i => ?_) hv⟩
  · rw [hp]; exact Y.in_block _ (Sum.inl i)
  rw [hp]; exact Y.in_block _ (Sum.inr i)
end Letter

end Katznelson.Lifting.Averaging.ZeroMean
end
