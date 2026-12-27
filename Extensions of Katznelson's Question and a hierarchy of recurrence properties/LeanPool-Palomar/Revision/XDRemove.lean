module
public import Revision.XDMixed

/-! Discard the constant part after the first derivative; expand on the genuine polynomial action. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} {f g : R} {w : I → ℕ} {q : E → I → R}

variable [Fintype I] [Fintype E] [Nonempty I]

theorem op_constant (v : I → R) (b : M I) :
    (∏ i, directOp (point I (v i))).val (C b) = 0 := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  rw [← Finset.prod_erase_mul _ _ (mem_univ i),op_mul]
  have he : (directOp (point I (v i))).val (C b) = 0 := by
    simp only [directOp,op_sum,op_smul,diff_apply,pderiv_C,smul_zero,Finset.sum_const_zero]
  rw [he,map_zero]

def fullForm (w : I → ℕ) (q : E → I → R) : Form I := ∑ e, whole w (q e)

theorem full_mixed (hf : Allowed g f) (w : I → ℕ) (q : E → I → R)
    (v : I → R) (hv : ∀ i, g ∣ v i) :
    eval (point I f) ((∏ i, directOp (point I (v i))).val (fullForm w q)) ∈
      differences g w (∑ e, purePoly (q e)) := by
  let b := ∑ e, purePoly (q e)
  have h : ∀ a, Allowed g a → eval (point I a) (fullForm w q - C b) ∈ differences g w b := by
    intro a ha
    have he := difference ha w b
    simpa [b,fullForm,map_sum,eval_whole] using he
  have hi := mixed_allowed _ _ h v hv univ f hf
  rwa [map_sub,op_constant,sub_zero] at hi


end Katznelson.Substitutions
end
