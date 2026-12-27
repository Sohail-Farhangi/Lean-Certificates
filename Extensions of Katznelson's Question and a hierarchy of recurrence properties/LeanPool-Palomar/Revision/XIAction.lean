module
public import Revision.XICore

/-! The weighted action associated to a list of tensor densities. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} [Fintype I]
def multiplier (w : I → ℕ) (f : R) : M I :=
  ∏ i : I, atX i (Polynomial.derivative f) ^ w i

def act (w : I → ℕ) (f : R) : M I →ₗ[ℚ] M I where
  toFun p := multiplier w f * plug f p
  map_add' := by intros; rw [map_add,mul_add]
  map_smul' := by intros; rw [map_smul,mul_smul_comm]; rfl

variable (w : I → ℕ)

theorem act_def (f : R) (p : M I) : act w f p = multiplier w f * plug f p := rfl

theorem act_comp (f h : R) (p : M I) :
    act w h (act w f p) = act w (f.comp h) p := by
  rw [act_def,act_def,act_def,map_mul,plug_comp,←mul_assoc]
  congr 1
  simp only [multiplier,Polynomial.derivative_comp,map_prod,map_mul,map_pow,mul_pow,
    plug_atX,Finset.prod_mul_distrib]

omit [Fintype I] in
theorem plug_id (p : M I) : plug Polynomial.X p = p := by
  have he : (plug Polynomial.X : M I →ₐ[ℚ] M I) = AlgHom.id _ _ := by
    ext; simp [plug_X,atX]
  rw [he]; rfl

theorem act_id (p : M I) : act w Polynomial.X p = p := by
  simp [act_def,plug_id,multiplier]


end Katznelson.Substitutions
end
