module
public import Revision.ZLetter
public import Revision.ZTensor

/-! Finite-rank letters are closed under multiplication and centering. -/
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
namespace Letter
variable {x y : R}
theorem mul (he : Transitive φ H) (hs : Stable Y H) (hx : Letter Y H x)
    (hy : Letter Y H y) : Letter Y H (x*y) := by
  obtain ⟨U,hu⟩ := hx
  obtain ⟨V,hv⟩ := hy
  obtain ⟨A,ha⟩ := Y.recover U.frame hs U.comm
  obtain ⟨B,hb⟩ := Y.recover V.frame hs V.comm
  obtain ⟨P,hp⟩ := Tile.of_rule he hs (Rule.tensor_sol ha hb)
  obtain ⟨a,hax,rfl⟩ := hu
  obtain ⟨b,hby,rfl⟩ := hv
  refine ⟨P,?_⟩
  rw [hp]
  exact ⟨_,fun _ => Y.S.mul_mem (hax _) (hby _),Rule.expand _ _ _ _⟩

theorem center (he : Transitive φ H) (hs : Stable Y H) (hx : Letter Y H x) :
    Letter Y H (x-Y.e x) := by
  obtain ⟨P,hp,hq⟩ := shared he hs hx (from_base hs (Y.mem x))
  exact ⟨P,P.space.sub_mem hp hq⟩

theorem subtract (he : Transitive φ H) (hs : Stable Y H) (hx : Letter Y H x)
    (hy : Letter Y H y) : Letter Y H (x-y) := by
  obtain ⟨P,hp,hq⟩ := shared he hs hx hy
  exact ⟨P,P.space.sub_mem hp hq⟩
end Letter

end Katznelson.Lifting.Averaging.ZeroMean
end
