module
public import Revision.XIFactors

/-! The denominator is permutation invariant; no sign choice is needed. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} {i j : I} {f g : R} {w m : I → ℕ} {p q : M I}

theorem rename_denom [Fintype I] (g : R) (e : Equiv.Perm I) :
    rename e (denom g I) = denom g I := by
  unfold denom
  rw [map_prod]
  apply Fintype.prod_equiv (Equiv.sumCongr e (Equiv.prodCongr e e))
  rintro (i | ⟨i,j⟩)
  · change rename e (atX i g) = atX (e i) g
    rw [on_atX,rename_X]
    rfl
  · by_cases h : i = j
    · simp [h,divisor]
    simp [divisor,h,wall]

theorem rename_eval (x : I → ℚ) (e : Equiv.Perm I) (q : M I) :
    eval x (rename e q) = eval (x ∘ e) q := by
  have hh : (MvPolynomial.eval x).comp (rename e).toRingHom =
      MvPolynomial.eval (x ∘ e) := by
    ext <;> simp [RingHom.comp_apply,AlgHom.toRingHom_eq_coe]
  exact DFunLike.congr_fun hh q


end Katznelson.Substitutions
end
