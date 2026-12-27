module
public import Revision.ADCollision

/-! The coefficient of degree i+1 is the only obstruction to dropping from degree i+1 to i. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Polynomial Degree
theorem fall_degree {i : ℕ} {p : Poly} (hp : p.natDegree ≤ i+1)
    (h : p.coeff (i+1) = 0) : p.natDegree ≤ i := by
  by_contra hh
  rw [← show p.natDegree = i+1 by omega] at h
  have he := leadingCoeff_eq_zero.mp h
  subst p
  simp at hh

theorem diff_visit {i : ℕ} {p : Poly} (hp : p.natDegree = i+2) {k : ℤ} (hk : 0 < k) :
    (taylor k p - p).coeff (i+1) ≠ 0 := by
  have hn : p ≠ 0 := by rintro rfl; simp at hp
  rw [coeff_sub,next_coeff hp,add_sub_cancel_right]
  exact mul_ne_zero (mul_ne_zero (by positivity) (leadingCoeff_ne_zero.mpr hn)) hk.ne'

theorem plus_degree {k : ℕ} {p q : Poly} (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k) :
    (p+q).natDegree ≤ k := (natDegree_add_le _ _).trans (max_le hp hq)

end Katznelson.Lifting.Averaging.ZeroMean
end
