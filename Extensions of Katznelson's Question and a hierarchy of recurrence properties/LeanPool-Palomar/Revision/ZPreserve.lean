module
public import Revision.ZRespect

/-! Preservation in both directions implies covariance of conditional expectation. -/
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
theorem Base.respect (Y : Base φ) (hs : ∀ x, φ.m (g x) = φ.m x)
    (h : ∀ x ∈ Y.S, g x ∈ Y.S) (hi : ∀ x ∈ Y.S, g⁻¹ x ∈ Y.S) : Respect Y g := by
  refine ⟨hs,fun x => Eq.symm (Y.test_unique (h _ (Y.mem x)) ?_)⟩
  intro z hz
  obtain ⟨y,rfl⟩ := g.surjective z
  have hm : g.symm (g y) ∈ Y.S := hi _ hz
  rw [g.symm_apply_apply] at hm
  rw [← map_mul g,← map_mul g,hs,hs,Y.tested _ _ hm]

end Katznelson.Lifting.Averaging.ZeroMean
end
