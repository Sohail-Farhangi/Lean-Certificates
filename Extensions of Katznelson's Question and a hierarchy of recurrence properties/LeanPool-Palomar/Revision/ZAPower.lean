module
public import Revision.ZABasic

/-! Integer powers of an affine rotation and the inverse law for its degree stabilizer. -/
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
theorem power (p : Poly) (n : ℤ) : F.move p 1 ^ n = F.move p n := by
  induction n using Int.induction_on with
  | zero => simp [move,F.zero]
  | succ n ih => rw [zpow_add,zpow_one,ih,F.move_mul]
  | pred n ih =>
    apply mul_right_cancel (b:=F.move p 1)
    rw [← zpow_add_one,F.move_mul,sub_add_cancel,ih]

theorem inverse {g : Sym R} (hg : g ∈ F.group i p) : g⁻¹ ∈ F.group i p := by
  obtain ⟨u,t,h,rfl⟩ := hg
  refine ⟨_,_,?_,F.inv u t⟩
  have he : -taylor (-t) u + taylor (-t) p - p = -taylor (-t) (u+taylor t p-p) := by
    rw [map_sub,map_add,taylor_taylor,neg_add_cancel,taylor_zero]
    abel
  rwa [he,natDegree_neg,natDegree_taylor]
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
