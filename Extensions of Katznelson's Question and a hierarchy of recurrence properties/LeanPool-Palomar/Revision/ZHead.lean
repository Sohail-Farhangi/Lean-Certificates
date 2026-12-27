module
public import Revision.ZCentral

/-! Central relative spaces, and a criterion for their projections to commute. -/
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

def Central := ∀ L : Module.End ℝ R, Local Y H L → Symmetric φ L →
  ∀ x ∈ P.space, L x ∈ P.space

def Dark := ∀ x ∈ P.space, Y.e x = 0

theorem unique (x y : R) (hx : x ∈ P.space) (hy : y ∈ P.space)
    (he : ∀ z ∈ P.space, φ.m (x*z) = φ.m (y*z)) : x = y := by
  apply sub_eq_zero.mp
  apply φ.separate
  rw [sub_mul,map_sub,he _ (P.space.sub_mem hx hy),sub_self]

theorem pair (x y : R) (hy : y ∈ P.space) : φ.m (P.op x * y) = φ.m (x*y) := by
  rw [P.symm,P.fixed.mpr hy]

theorem commute (h : P.Central) {L : Module.End ℝ R} (hl : Local Y H L)
    (hs : Symmetric φ L) (x : R) : P.op (L x) = L (P.op x) := by
  apply P.unique _ _ (P.mem _) (h L hl hs _ (P.mem _))
  intro z hz
  rw [P.pair _ _ hz, hs,hs,P.pair _ _ (h L hl hs _ hz)]

theorem from_entry {L : Module.End ℝ R} (hl : Local Y H L)
    (hx : ∀ i, L (P.u i) ∈ P.space) (x : R) (hm : x ∈ P.space) :
    L x ∈ P.space := by
  obtain ⟨a,ha,rfl⟩ := hm
  simp only [dotProduct,map_sum,hl.1 _ (ha _)]
  exact P.space.sum_mem fun i _ => P.overSpace _ (ha i) _ (hx i)

theorem C (v : ι → R) (h : P.space = Y.block v)
    (ht : ∀ L : Module.End ℝ R, Local Y H L → Symmetric φ L → ∀ i, L (v i) ∈ P.space) :
    P.Central := by
  intro L hl hs x hx
  rw [h] at hx
  obtain ⟨a,ha,rfl⟩ := hx
  simp only [dotProduct,map_sum,hl.1 _ (ha _)]
  exact P.space.sum_mem fun i _ => P.overSpace _ (ha i) _ (ht L hl hs i)
end Tile

end Katznelson.Lifting.Averaging.ZeroMean
end
