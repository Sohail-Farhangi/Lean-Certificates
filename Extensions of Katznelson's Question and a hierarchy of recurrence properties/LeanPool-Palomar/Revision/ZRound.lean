module
public import Revision.ZTranslate
public import Revision.ZCut

/-! Forward and backward translations of a relative intersection. -/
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
theorem back (h : Respect Y g) (ht : Transports g H H') (x : R) :
    x ∈ (P.shift h ht).space ↔ g⁻¹ x ∈ P.space := by
  have hh := P.shift_mem h ht (g.symm x)
  rwa [g.apply_symm_apply] at hh

def overlap (h : Respect Y g) (ht : Transports g H H) (n : ℤ) :=
  P.space ⊓ (P.shift (h.zpow n) (ht.zpow n)).space

theorem round (h : Respect Y g) (ht : Transports g H H) (n : ℤ) (x : R) :
    (g^n) x ∈ P.overlap h ht n ↔ x ∈ P.overlap h ht (-n) := by
  rw [overlap,overlap,Submodule.mem_inf,Submodule.mem_inf,shift_mem,back,zpow_neg,inv_inv]
  exact and_comm
theorem diff (h : Respect Y g) (ht : Transports g H H) {n m : ℤ}
    (hp : P.overlap h ht m = P.overlap h ht n)
    (hm : P.overlap h ht (-m) = P.overlap h ht (-n)) (x : R) :
    (g^(m-n)) x ∈ P.overlap h ht (-n) ↔ x ∈ P.overlap h ht (-n) := by
  conv_lhs => rw [← P.round h ht n]
  conv_rhs => rw [← hm,← P.round h ht m,hp]
  have he : (g^n) ((g^(m-n)) x) = (g^m) x := by
    change (g^n * g^(m-n)) x = _
    rw [← zpow_add,show n + (m - n) = m by omega]
  rw [he]
end Tile

end Katznelson.Lifting.Averaging.ZeroMean
end
