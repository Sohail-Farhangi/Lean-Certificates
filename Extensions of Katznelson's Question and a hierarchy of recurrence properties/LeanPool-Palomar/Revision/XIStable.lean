module
public import Revision.XIConditions
public import Revision.XIMulti

/-! Substitutions and their affine combinations preserve every regularity condition. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} {i j : I} {f g : R} {w m : I → ℕ} {p q : M I}

variable [Fintype I]

theorem Regular.act (h : Regular g w m p) (hf : Allowed g f) :
    Regular g w m (Substitutions.act w f p) := by
  refine ⟨h.weight,h.mass,?_,?_⟩
  · intro i hi
    apply dvd_mul_of_dvd_right
    have h' := map_dvd (plug f) (h.boundary _ hi)
    rw [plug_atX] at h'
    exact dvd_trans (map_dvd _ hf.into) h'
  intro i j hne hi hj
  have ha := dvd_trans (wall_preserve f i j) (map_dvd (plug f) (h.collision _ _ hne hi hj))
  have hb := wall_diff i j (Polynomial.derivative f)
  convert dvd_add (dvd_mul_of_dvd_left ha (multiplier w f * atX j (Polynomial.derivative f)))
    (dvd_mul_of_dvd_left hb ((m j : M I) * multiplier w f * plug f (pderiv i p))) using 1
  simp only [transverse,act_partial hi,act_partial hj,map_sub,map_mul,map_natCast]
  ring

theorem Regular.stable (h : Regular g w m p) (u : Mix g) :
    Regular g w m (u.effect w p) := by
  induction u with
  | single f hf => exact h.act hf
  | join s _ _ _ ha hb hc => exact ha.combine hb hc s


end Katznelson.Substitutions
end
