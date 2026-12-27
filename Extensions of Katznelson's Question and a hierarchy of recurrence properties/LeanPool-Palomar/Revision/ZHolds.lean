module
public import Revision.ZPass

/-! A symmetry carrying a module onto itself does so at every integral time. -/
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
namespace Tile
variable (P : Tile Y H)
def holds : Subgroup (Sym R) where
  carrier := {a | ∀ x, a x ∈ P.space ↔ x ∈ P.space}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {a b} ha hb x => (ha (b x)).trans (hb x)
  inv_mem' := by
    intro a ha x
    have e := (ha (a.symm x)).symm
    rwa [a.apply_symm_apply] at e

theorem holds_zpow (h : ∀ x, g x ∈ P.space ↔ x ∈ P.space) (k : ℤ)
    {x : R} (hx : x ∈ P.space) : (g^k) x ∈ P.space :=
  ((show g^k ∈ P.holds from P.holds.zpow_mem h k) x).mpr hx
end Tile

end Katznelson.Lifting.Averaging.ZeroMean
end
