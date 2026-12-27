module
public import Revision.ZACharge

/-! Coefficient arithmetic for inverses and powers; the kernel acts at the previous grade. -/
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
variable {F} {g : Sym R} {c : ℤ}
theorem Charge.inv (h : F.Charge i p c g) : F.Charge i p (-c) g⁻¹ := by
  obtain ⟨u,t,hu,e,rfl⟩ := h
  have he : -taylor (-t) u + taylor (-t) p - p = -taylor (-t) (u+taylor t p-p) := by
    rw [map_sub,map_add,taylor_taylor,neg_add_cancel,taylor_zero]; abel
  refine ⟨_,_,?_,?_,F.inv u t⟩
  · rwa [he,natDegree_neg,natDegree_taylor]
  rw [he,coeff_neg,coeff_fix hu,e]

theorem Charge.power (h : F.Charge i p c g) (l : ℤ) :
    F.Charge i p (c*l) (g^l) := by
  induction l using Int.induction_on with
  | zero =>
    rw [mul_zero,zpow_zero]
    refine ⟨0,0,?_,?_,F.zero.symm⟩ <;> simp
  | succ n ih => rw [mul_add,mul_one,zpow_add,zpow_one]; exact ih.mul h
  | pred n ih => rw [mul_sub,mul_one,zpow_sub,zpow_one,sub_eq_add_neg]; exact ih.mul h.inv

theorem Charge.src (h : g ∈ F.group (i+1) p) : ∃ b, F.Charge i p b g := by
  obtain ⟨u,t,hu,rfl⟩ := h
  exact ⟨_,u,t,hu,rfl,rfl⟩
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
