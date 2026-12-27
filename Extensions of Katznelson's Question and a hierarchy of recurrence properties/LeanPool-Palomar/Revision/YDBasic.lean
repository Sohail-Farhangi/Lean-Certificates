module
public import Revision.APLift
public import Mathlib.Algebra.Polynomial.Taylor

/-! Finite differencing for polynomial-valued steps in the dilation argument. Tags bound polynomials up to lower-degree error. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial
namespace FinitePattern

abbrev R := Polynomial ℤ
abbrev Poly := Polynomial R
abbrev Tag := ℕ × Poly

def Fits (u : Tag) (p : Poly) := u.2.natDegree ≤ u.1+1 ∧ (p-u.2).natDegree ≤ u.1

def Covered (M : Multiset Tag) (F : Set Poly) :=
  ∀ p ∈ F, p.natDegree = 0 ∨ ∃ u ∈ M, Fits u p

theorem minus {k : ℕ} {p q : Poly} (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k) :
    (p-q).natDegree ≤ k := (natDegree_sub_le _ _).trans (max_le hp hq)

theorem difference {p : Poly} {k : ℕ} (hp : p.natDegree ≤ k+1) (t : (Polynomial ℤ)) :
    (taylor t p - p).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_sub]
  rcases lt_or_ge p.natDegree j with h|h
  · rw [coeff_eq_zero_of_natDegree_lt h,coeff_eq_zero_of_natDegree_lt
      (by rwa [natDegree_taylor]),sub_zero]
  rw [show j = p.natDegree by omega,coeff_taylor_natDegree,leadingCoeff,sub_self]

theorem drift {u : Tag} {r : Poly} (h : Fits u r) (d : (Polynomial ℤ)) :
    (taylor d r-u.2).natDegree ≤ u.1 := by
  have he : taylor d r - u.2 = taylor d (r-u.2) + (taylor d u.2 - u.2) := by
    rw [map_sub]; abel
  rw [he]
  exact (natDegree_add_le _ _).trans
    (max_le (by rw [natDegree_taylor]; exact h.2) (difference h.1 d))

theorem drift_sub {u v : Tag} {r : Poly} (h : Fits u r)
    (hv : v.2.natDegree ≤ v.1+1) (he : v.1 ≤ u.1) (d : (Polynomial ℤ)) :
    Fits (u.1,u.2-v.2) (taylor d r-v.2) := by
  refine ⟨minus h.1 (hv.trans (Nat.succ_le_succ he)),?_⟩
  change (taylor d r-v.2-(u.2-v.2)).natDegree ≤ u.1
  rw [sub_sub_sub_cancel_right]; exact drift h d
end FinitePattern

end Katznelson.Lifting.Averaging
end
