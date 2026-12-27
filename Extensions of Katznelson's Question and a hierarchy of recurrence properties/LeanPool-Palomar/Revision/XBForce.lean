module
public import Revision.XACoset
public import Revision.XATorsion
public import Revision.XIMix

/-! Constant projections on polynomial images vanish when the map admits an affine annihilator. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions

variable {A V B : Type} [AddCommGroup A] [AddCommGroup V] [Module ℚ V]
    [AddCommGroup B] {d : ℕ} {p : A → V}

theorem projection_rat (hd : Divided A) (hp : Fits d p) (L : V →+ B)
    (hL : ∀ x, L (p x) = L (p 0)) (a : A) (r : ℚ) :
    L (r • p a) = L (r • p 0) := by
  refine constant_mod hd (hp.map (L.comp (smulAddHom ℚ V r))) r.den_pos ?_ a
  intro x
  change r.den • L (r • p x) = r.den • L (r • p 0)
  have he (v : V) : r.den • (r • v) = r.num • v := by
    rw [← Nat.cast_smul_eq_nsmul ℚ,← Int.cast_smul_eq_zsmul ℚ,smul_smul,Rat.den_mul_eq_num]
  rw [← map_nsmul,← map_nsmul,he,he,map_zsmul,map_zsmul,hL x]

theorem mix_projection {g : R} (F : R → V) (L : V →+ B)
    (h : ∀ f, Allowed g f → ∀ r : ℚ, L (r • F f) = L (r • F Polynomial.X))
    (u : Mix g) (r : ℚ) : L (r • u.run F) = L (r • F Polynomial.X) := by
  induction u generalizing r with
  | single f hf => exact h _ hf _
  | join s a b c ha hb hc =>
    rw [Mix.run,smul_add,smul_smul,smul_sub,map_add,map_sub,ha,hb,hc,sub_self,add_zero]


end Katznelson.Additive
end
