module
public import Revision.TShear

/-! The two contributions to the error of a sheared translation occur in different coordinates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


variable {n : ℕ} {i j : Fin n} {f : Pool → Pool}

theorem shear_bound (h : i < j) (hf : Continuous f) (t d : Token) {ε : ℝ} (he : 0 < ε)
    (hi : ∀ y : Pool, dist (sign t*y) y < ε)
    (hj : ∀ y z : Pool, dist (f (sign t*y)*z) ((sign d*f y)*z) < ε) (x : X n) :
    dist ((shear h hf).home ((J i t).home x)) ((J j d).home ((shear h hf).home x)) < ε := by
  simp only [shear_apply,J,L_apply,key,Prod.dist_eq,max_lt_iff,dist_self]
  refine ⟨he,(dist_pi_lt_iff he).mpr fun k => ?_⟩
  by_cases hki : k = i
  · subst k
    simpa only [Pi.mul_apply,single_same,single_other _ h.ne,one_mul] using! hi (x.2 i)
  by_cases hkj : k = j
  · subst k
    simpa only [Pi.mul_apply,single_same,single_other _ hki,one_mul,mul_assoc] using!
      hj (x.2 i) (x.2 j)
  simp [single_other _ hki,single_other _ hkj,he]

end Katznelson.Stack
end
