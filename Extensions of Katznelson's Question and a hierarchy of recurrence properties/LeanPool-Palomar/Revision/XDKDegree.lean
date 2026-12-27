module
public import Revision.XQBend
public import Revision.AWMean

/-! Exact drop by one for differences of distinct translates. The phase is an irrational times an integer polynomial. -/
@[expose] public section
noncomputable section
namespace Katznelson.Steps.Bands
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace ComplexConjugate
open Lifting.Averaging Lifting.Averaging.Walsh Lifting.Averaging.Weight

open Polynomial

theorem linear_step (p : Polynomial ℤ) (h : p.natDegree ≤ 1) (a b : ℤ) :
    p.eval a - p.eval b = p.coeff 1 * (a-b) := by
  have he := eq_X_add_C_of_natDegree_le_one h
  calc
    p.eval a - p.eval b = Polynomial.eval a (C (p.coeff 1)*X + C (p.coeff 0)) -
                          Polynomial.eval b (C (p.coeff 1)*X + C (p.coeff 0)) := by rw [← he]
    _ = _ := by simp; ring

theorem difference_degree {p : Polynomial ℤ} {m : ℕ} (hd : p.natDegree = m+1)
    {a b : ℤ} (hne : a ≠ b) :
    (taylor a p - taylor b p).natDegree = m := by
  have hw : (hasseDeriv m p).natDegree ≤ 1 :=
    (natDegree_hasseDeriv_le p m).trans (by omega)
  have hn : (taylor a p - taylor b p).coeff m ≠ 0 := by
    rw [coeff_sub,taylor_coeff,taylor_coeff,linear_step _ hw,hasseDeriv_coeff,
      Nat.add_comm 1 m, ← hd]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast (Nat.choose_pos (by omega : m ≤ p.natDegree)).ne')
      (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < p.natDegree)))) (sub_ne_zero.mpr hne)
  apply le_antisymm _ (le_natDegree_of_ne_zero hn)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_sub]
  by_cases e : i = p.natDegree
  · rw [e,coeff_taylor_natDegree,coeff_taylor_natDegree,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega),
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega),sub_self]

end Katznelson.Steps.Bands
end
