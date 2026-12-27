module
public import Revision.XDParts

/-! Combine all derivative rows. On a target this gives exactly the permutation multiplicity. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} {f g : R} {w : I → ℕ} {q : E → I → R}

variable [Fintype I] [DecidableEq I]

def assemble : (Rows I → M I) →ₗ[ℚ] M I where
  toFun v := ∑ r : Rows I, rename r.1 (parts r.2 (v r))
  map_add' := by intros; simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum]

theorem on_target (p : M I) :
    assemble (target p) = (Fintype.card (Equiv.Perm I) : ℚ) • p := by
  simp only [assemble,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_prod_type]
  have he (e : Equiv.Perm I) :
      ∑ s, rename e (parts s (target p (e,s))) = p := by
    rw [Finset.sum_eq_single (off I)]
    · simp [target,parts_off,rename_rename]
    · intro s _ hs; simp [target,hs]
    · simp
  simp [he,Algebra.smul_def]


end Katznelson.Substitutions
end
