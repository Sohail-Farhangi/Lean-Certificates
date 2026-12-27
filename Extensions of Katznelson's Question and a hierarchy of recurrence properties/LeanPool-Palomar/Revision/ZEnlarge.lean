module
public import Revision.ZTranslate

/-! A finite relative space can be promoted once the larger transformation family preserves it. -/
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
variable {H' : Acts R} {g : Sym R}
namespace Tile
variable (P : Tile Y H)
theorem comm_iff (h : Respect Y g) (hx : ∀ x, g x ∈ P.space ↔ x ∈ P.space)
    (x : R) : P.op (g x) = g (P.op x) := by
  apply P.unique _ _ (P.mem _) ((hx _).mpr (P.mem _))
  intro z hz
  obtain ⟨y,rfl⟩ := g.surjective z
  rw [P.pair _ _ hz,← map_mul,← map_mul,h.state,h.state,P.pair _ _ ((hx _).mp hz)]

def enlarge (H' : Acts R) (hh : ∀ a ∈ H', Respect Y a)
    (hx : ∀ a ∈ H', ∀ x, a x ∈ P.space ↔ x ∈ P.space) : Tile Y H' where
  I := P.I
  finite := inferInstance
  u := P.u
  frame := P.frame
  comm := ⟨P.comm.1,fun a ha => P.comm_iff (hh a ha) (hx a ha)⟩
end Tile

end Katznelson.Lifting.Averaging.ZeroMean
end
