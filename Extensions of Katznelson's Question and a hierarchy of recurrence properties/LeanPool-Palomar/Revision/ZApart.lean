module
public import Revision.ZPeriod
public import Revision.ZFull

/-! Nonoverlap of commuting projections gives vanishing conditional correlations, not merely scalar orthogonality. -/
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
theorem apart (Q : Tile Y H) (hc : P.Central) (ho : P.space ⊓ Q.space = ⊥)
    {x y : R} (hx : x ∈ Q.space) (hy : y ∈ P.space) : Y.e (x*y) = 0 := by
  have h : P.op x ∈ P.space ⊓ Q.space := by
    refine ⟨P.mem x,Q.fixed.mp ?_⟩
    rw [← P.commute hc Q.local_op Q.symm,Q.fixed.mpr hx]
  rw [ho,Submodule.mem_bot] at h
  apply (Y.trivial_iff _).mpr
  intro c hmem
  rw [mul_assoc,mul_comm y,← P.pair x _ (P.overSpace c hmem _ hy),h,zero_mul,map_zero]

theorem orthog (he : Transitive φ H) (hs : Stable Y H) (h : Respect Y g)
    (ht : Transports g H H) (hc : P.Central) (hd : P.Dark)
    (hp : ∀ (U : Tile Y H) (k : ℤ), U.Dark → 0 < k →
      (∀ x, (g^k) x ∈ U.space ↔ x ∈ U.space) → U.space = ⊥) :
    ∀ᶠ n : ℤ in atTop, ∀ x ∈ P.space, ∀ y ∈ P.space, Y.e ((g^n) x * y) = 0 := by
  have ho : ∀ᶠ n in atTop, P.overlap h ht n = ⊥ := by
    by_contra hh
    obtain ⟨U,k,hU,h0,hk,hx⟩ := P.periodic he hs h ht hc hd (not_eventually.mp hh)
    exact h0 (hp U k hU hk hx)
  filter_upwards [ho] with n hn x hx y hy
  exact P.apart _ hc hn ((P.shift_mem _ _ x).mpr hx) hy
end Tile

end Katznelson.Lifting.Averaging.ZeroMean
end
