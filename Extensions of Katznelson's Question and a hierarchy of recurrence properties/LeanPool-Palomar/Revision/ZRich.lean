module
public import Revision.ZLetter
public import Revision.ZFull

/-! A central centered space containing any given pair of centered letters. -/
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
theorem subtract_into (P Q : Tile Y H) (h : ∀ i, P.u i - Y.e (P.u i) ∈ Q.space)
    {x : R} (hx : x ∈ P.space) (hx' : Y.e x = 0) : x ∈ Q.space := by
  have hs : x - Y.e x ∈ Q.space := by
    obtain ⟨c,hc,rfl⟩ := hx
    simp only [dotProduct,map_sum,Y.pull _ (hc _),← Finset.sum_sub_distrib,← mul_sub]
    exact Q.space.sum_mem fun i _ => Q.overSpace _ (hc i) _ (h i)
  rwa [hx',sub_zero] at hs
end Tile

theorem Letter.rich (he : Transitive φ H) (hs : Stable Y H) {x y : R}
    (hx : Letter Y H x) (hy : Letter Y H y) (hx' : Y.e x = 0) (hy' : Y.e y = 0) :
    ∃ P : Tile Y H, P.Dark ∧ P.Central ∧ x ∈ P.space ∧ y ∈ P.space := by
  obtain ⟨U,hux,huy⟩ := Letter.shared he hs hx hy
  obtain ⟨A,ha⟩ := Y.recover U.frame hs U.comm
  obtain ⟨P,hd,hc,h⟩ := A.all_sol he hs
  exact ⟨P,hd,hc,U.subtract_into P (h _ ha) hux hx',U.subtract_into P (h _ ha) huy hy'⟩

end Katznelson.Lifting.Averaging.ZeroMean
end
