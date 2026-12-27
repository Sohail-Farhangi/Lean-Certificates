module
public import Revision.ZABasic

/-! Joint ergodicity on the paths implies ergodicity at every pivot polynomial and every grade. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Polynomial Degree
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R}
namespace Drift
variable (F : Drift φ) {Y : Base φ} {p q r : Poly} {i j : ℕ}
theorem ergodic (i : ℕ) (p : Poly) : Transitive φ (F.group i p) := by
  intro x hx
  have hf (c t : ℤ) : F.a (C c) t (F.a (-p) 0 x) = F.a (-p) 0 x := by
    have h : F.a (p+C c-taylor t p) t ∈ F.group i p :=
      ⟨_,_,by rw [sub_add_cancel,add_sub_cancel_left,natDegree_C]; omega,rfl⟩
    have a := congrArg (F.a (-p) 0) (hx _ h)
    change (F.a (-p) 0 * F.a (p+C c-taylor t p) t) x = _ at a
    change (F.a (C c) t * F.a (-p) 0) x = _
    rw [F.mul,taylor_zero,zero_add,← add_sub_assoc,neg_add_cancel_left] at a
    rw [F.mul,map_neg,add_zero,← sub_eq_add_neg]
    exact a
  have ha := F.erg _ hf
  rw [F.preserves] at ha
  apply (F.a (-p) 0).injective
  rwa [AlgEquiv.commutes]
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
