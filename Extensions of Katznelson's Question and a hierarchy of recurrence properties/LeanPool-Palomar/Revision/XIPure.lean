module
public import Revision.XICore

/-! Finite decompositions into univariate pure tensors over the coefficient field. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} {i j : I} {f g : R} {w m : I → ℕ} {p q : M I}

variable [Fintype I]

def purePoly (q : I → R) : M I := ∏ i, atX i (q i)

theorem pure_mul (v z : I → R) :
    purePoly (fun i => v i * z i) = purePoly v * purePoly z := by
  simp only [purePoly,map_mul,Finset.prod_mul_distrib]

theorem pure_one_at (i : I) (u : R) [DecidableEq I] :
    purePoly (fun j => if j = i then u else 1) = atX i u := by
  unfold purePoly
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hn; simp [hn]
  · simp

theorem decompose [Nonempty I] (p : M I) :
    ∃ (E : Type) (_ : Fintype E) (a : E → I → R), p = ∑ e, purePoly (a e) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨i⟩ := ‹Nonempty I›
    refine ⟨Unit,inferInstance,fun _ j => if j = i then Polynomial.C c else 1,?_⟩
    simp [pure_one_at,atX]
  | add p q hp hq =>
    obtain ⟨E,t,a,he⟩ := hp
    obtain ⟨F,r,b,hf⟩ := hq
    refine ⟨E ⊕ F,inferInstance,Sum.elim a b,?_⟩
    simp [he,hf,Fintype.sum_sum_type]
  | mul_X p i hp =>
    obtain ⟨E,t,a,he⟩ := hp
    refine ⟨E,t,fun e j => a e j * (if j = i then Polynomial.X else 1),?_⟩
    rw [he,Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [pure_mul (a e) (fun j => if j = i then Polynomial.X else 1),pure_one_at]
    simp [atX]


end Katznelson.Substitutions
end
