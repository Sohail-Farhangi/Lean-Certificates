module
public import Revision.ZMax

/-! The closed algebra of an invariant algebra is invariant, by testing on its orthogonal complement. -/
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
theorem Base.dual (Y : Base φ) {x : R}
    (h : ∀ z, (∀ a ∈ Y.S, φ.m (a*z) = 0) → φ.m (x*z) = 0) : x ∈ Y.S := by
  have h0 (a : R) (ha : a ∈ Y.S) : φ.m (a*(x-Y.e x)) = 0 := by
    rw [mul_sub,map_sub,mul_comm a x,mul_comm a (Y.e x),Y.tested _ a ha,sub_self]
  have he : x - Y.e x = 0 := φ.separate (by
    rw [sub_mul,map_sub,h _ h0,h0 _ (Y.mem _),sub_self])
  rw [sub_eq_zero.mp he]
  exact Y.mem x

theorem DenseOver.invar {A : Subalgebra ℝ R} (h : DenseOver A Y)
    (hs : ∀ x, φ.m (g x) = φ.m x) (ha : ∀ x ∈ A, g x ∈ A)
    (x : R) (hx : x ∈ Y.S) : g x ∈ Y.S := by
  have he (a z : R) : φ.m (g a*z) = φ.m (a*g.symm z) := by
    rw [← hs (a*g.symm z),map_mul g,g.apply_symm_apply]
  apply Y.dual
  intro z hz
  rw [he]
  exact h.2 x hx _ (fun a h' => (he a z).symm.trans (hz _ (h.1 (ha _ h'))))

end Katznelson.Lifting.Averaging.ZeroMean
end
