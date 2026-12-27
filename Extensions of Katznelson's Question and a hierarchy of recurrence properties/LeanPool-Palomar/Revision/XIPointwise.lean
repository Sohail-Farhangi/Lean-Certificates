module
public import Revision.XITarget

/-! Target membership tested at every rational specialization. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} [Fintype I] [Fintype E] {g : R} {w : I → ℕ} {q : E → I → R}

theorem target_eval (f : R) (x : I → ℚ) :
    (fun r => eval x (target (act w f (∑ e, purePoly (q e))) r)) =
      direct w q (fun i => f.eval (x i)) (fun i => (Polynomial.derivative f).eval (x i)) := by
  classical
  funext r
  by_cases hs : r.2 = off I
  · simp only [target,hs,↓reduceIte,direct,map_sum,at_pure,off]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hs
  have ht : r.2 i = true := by simpa [off] using hi
  simp only [target,ite_eq_right hs,map_zero,direct]
  symm
  apply Finset.sum_eq_zero
  intro e _
  exact Finset.prod_eq_zero (mem_univ i) (by simp [ht,ordinary])

theorem eval_target_mix (hg : 0 < g.natDegree) (hw : ∀ i, w i ≠ 1)
    (hd : ∀ e i, w i = 0 → g ∣ q e i) (u : Mix g) (x : I → ℚ) :
    (fun r => eval x (target (u.effect w (∑ e, purePoly (q e))) r)) ∈
      Submodule.span ℚ (Set.range (symbols w q : (I → Jet ℚ) → Rows I → ℚ)) := by
  let U := Submodule.span ℚ (Set.range (symbols w q : (I → Jet ℚ) → Rows I → ℚ))
  induction u with
  | single f hf =>
    rw [show (Mix.single f hf).effect w (∑ e, purePoly (q e)) =
      act w f (∑ e, purePoly (q e)) from rfl,target_eval]
    exact direct_span hg hw hd _ _
  | join s a b c ha hb hc =>
    convert U.add_mem ha (U.smul_mem s (U.sub_mem hb hc)) using 1
    ext r
    simp only [target,Mix.effect,Mix.run,Pi.add_apply,Pi.sub_apply,Pi.smul_apply]
    split <;> simp [Algebra.smul_def]


end Katznelson.Substitutions
end
