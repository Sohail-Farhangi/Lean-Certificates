module
public import Revision.XISplit

/-! Symmetry enforces the equal-mass transverse condition for pure powers. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} {f g : R} {w : I → ℕ} {q : E → I → R}

variable [Fintype I]
def tensorPower (I : Type) [Fintype I] (q : R) := purePoly (fun _ : I => q)

theorem tensor_invariant (e : Equiv.Perm I) (q : R) :
    rename e (tensorPower I q) = tensorPower I q := by
  unfold tensorPower purePoly
  rw [map_prod]
  apply Fintype.prod_equiv e
  intro i
  rw [on_atX,rename_X]
  rfl

theorem power_regular (I : Type) [Fintype I] {q : R} (hq : g ∣ q) :
    Regular g (fun _ : I => 0) (fun _ => 1) (tensorPower I q) := by
  classical
  refine ⟨by simp,by simp,fun i _ => ?_,?_⟩
  · exact (map_dvd _ hq).trans (Finset.dvd_prod_of_mem (fun j => atX j q) (mem_univ i))
  intro i j h _ _
  let e := Equiv.swap i j
  have h1 := pderiv_rename e.injective i (tensorPower I q)
  rw [tensor_invariant,show e i = j by simp [e]] at h1
  have h2 : merge i j ∘ e = merge i j := by
    funext k
    by_cases hi : k = i
    · subst k; simp [merge,e]
    by_cases hj : k = j
    · subst k; simp [merge,e]
    simp [e,Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [zero_on_wall]
  simp only [transverse,Nat.cast_one,one_mul,h1,diagonal,map_sub,rename_rename,h2,sub_self]


end Katznelson.Substitutions
end
