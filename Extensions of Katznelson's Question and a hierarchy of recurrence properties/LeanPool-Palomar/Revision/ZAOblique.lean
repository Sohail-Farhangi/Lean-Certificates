module
public import Revision.ZACharge
public import Revision.ZAMod

/-! Explicit lifts of residues and the nonzero charge of an oblique return. -/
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
def rep (i : ℕ) (j : ℤ) := F.a (C j * X^(i+1)) 0

theorem rep_charge (i : ℕ) (p : Poly) (j : ℤ) : F.Charge i p j (F.rep i j) := by
  refine ⟨_,_,?_,?_,rfl⟩
  · rw [taylor_zero,add_sub_cancel_right]
    exact (natDegree_mul_le).trans (by simp)
  rw [taylor_zero,add_sub_cancel_right,coeff_C_mul_X_pow]
  simp

theorem oblique (h : (p-q).natDegree = i+2) {k : ℤ} (hk : 0 < k) :
    ∃ c, c ≠ 0 ∧ F.Charge i p c (F.move q k) := by
  have e : q - taylor k q + taylor k p - p = taylor k (p-q) - (p-q) := by
    rw [map_sub]; abel
  exact ⟨_,diff_visit h hk,_,_,by rw [e]; exact difference h.le k,by rw [e],rfl⟩
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
