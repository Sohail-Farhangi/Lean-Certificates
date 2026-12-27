module
public import Revision.ADBasic
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! The next-to-leading coefficient detects a shift of a nonlinear polynomial, even modulo constants. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial
namespace Degree
theorem next_coeff {p : Poly} {d : ℕ} (h : p.natDegree = d+1) (t : ℤ) :
    (taylor t p).coeff d = (↑(d+1 : ℕ) * p.leadingCoeff) * t + p.coeff d := by
  have h1 : (hasseDeriv d p).natDegree ≤ 1 :=
    (natDegree_hasseDeriv_le p d).trans (by omega)
  rw [taylor_coeff,eq_X_add_C_of_natDegree_le_one h1,eval_add,eval_mul,eval_X,eval_C,eval_C,
    hasseDeriv_coeff,hasseDeriv_coeff,add_comm 1 d,zero_add,Nat.choose_self,
    Nat.cast_one,one_mul,Nat.choose_succ_self_right,leadingCoeff,h]

theorem shift_unique {p : Poly} (h : 1 < p.natDegree) {a c : ℤ}
    (hh : (taylor a p - taylor c p).natDegree = 0) : a = c := by
  obtain ⟨d,hd⟩ : ∃ d : ℕ, p.natDegree = d+1 := ⟨p.natDegree-1,by omega⟩
  have hn : p ≠ 0 := by rintro rfl; simp at h
  have he := coeff_eq_zero_of_natDegree_lt (p:=taylor a p - taylor c p)
    (show (taylor a p - taylor c p).natDegree < d by omega)
  rw [coeff_sub,next_coeff hd,next_coeff hd,sub_eq_zero,add_left_inj] at he
  exact mul_left_cancel₀ (mul_ne_zero (by positivity) (leadingCoeff_ne_zero.mpr hn)) he

theorem collisions {p q : Poly} (h : 1 < p.natDegree) :
    Set.Subsingleton {a : ℤ | (taylor a p - q).natDegree = 0} := by
  intro a ha c hc
  apply shift_unique h
  rw [← sub_sub_sub_cancel_right (taylor a p) (taylor c p) q]
  exact Nat.eq_zero_of_le_zero (minus (le_of_eq ha) (le_of_eq hc))
end Degree

end Katznelson.Lifting.Averaging
end
