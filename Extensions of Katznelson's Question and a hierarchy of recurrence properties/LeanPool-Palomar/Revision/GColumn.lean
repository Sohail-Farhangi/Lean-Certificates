module
public import Revision.GRep

/-! A column of M minus the identity has a crossed addition law. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Register
open Classical
variable (A : Register)

def col (j : A.I) (t : ℤ) (i : A.I) := A.M t i j - if i = j then 1 else 0

theorem col_off {i j : A.I} (h : i ≠ j) (t : ℤ) : A.col j t i = A.M t i j := by
  simp [col,h]

theorem col_phase (j i : A.I) (a : ℝ) :
    Centered (fun t => a * A.col j t i) := by
  apply Centered.scale
  by_cases he : i = j
  · subst i; simp only [col,A.diag,ite_true,sub_self,Int.cast_zero]; exact .zero
  simp only [A.col_off he]
  exact A.real _ _ he

theorem col_add (j : A.I) :
    ∀ᶠ t in around, ∀ᶠ s in around, ∀ i,
      A.col j (t+s) i = A.col j t i + ∑ k, A.M t i k * A.col j s k := by
  filter_upwards [A.mul] with t ht
  filter_upwards [ht] with s hs i
  simp only [col,hs,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

end Register

end Katznelson.Expressions
end
