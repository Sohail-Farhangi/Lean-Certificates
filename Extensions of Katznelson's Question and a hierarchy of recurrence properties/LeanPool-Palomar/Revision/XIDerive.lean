module
public import Revision.XIPinch

/-! The chain rule along a merged diagonal: the two old derivatives add at the identified coordinate. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} {i j : I} {f g : R} {w m : I → ℕ} {p q : M I}

variable [DecidableEq I]

theorem meet_partial (b l : Rest i) (p : M I) :
    pderiv l (meetAt i b p) =
      meetAt i b (pderiv l.val p) + if l = b then meetAt i b (pderiv i p) else 0 := by
  have hx (s : I) : pderiv l (meetAt i b (X s)) =
      meetAt i b (pderiv l.val (X s)) + if l = b then meetAt i b (pderiv i (X s)) else 0 := by
    by_cases e : s = i
    · subst s
      rw [meet_X,pinch_i,pderiv_X_of_ne (Ne.symm l.property),pderiv_X_self,map_zero,map_one,zero_add]
      by_cases h : l = b
      · subst l; simp
      rw [pderiv_X_of_ne (Ne.symm h),ite_eq_right h]
    by_cases h : s = l.val
    · subst s; simp [meet_X,pinch_val,pderiv_X_of_ne l.property]
    have hf : pinch i b s ≠ l := by
      intro he
      have hh := congrArg Subtype.val he
      simp [pinch,e,h] at hh
    simp [meet_X,pderiv_X_of_ne hf,pderiv_X_of_ne h,pderiv_X_of_ne e]
  induction p using MvPolynomial.induction_on with
  | C c => simp [meetAt]
  | add p q hp hq =>
    rw [map_add,map_add,hp,hq]
    by_cases h : l = b <;> simp only [map_add,h,↓reduceIte] <;> ring
  | mul_X p j hp =>
    rw [map_mul,pderiv_mul,hp,hx]
    by_cases h : l = b <;> simp only [pderiv_mul,map_add,map_mul,h,↓reduceIte] <;> ring


end Katznelson.Substitutions
end
