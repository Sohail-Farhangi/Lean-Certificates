module
public import Revision.UMGlobal

/-! Polynomial representatives with values in an arbitrary finite-dimensional real vector space. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Curves
open NormedSpace

open Jets
variable {A : Register} {E : Type} [AddCommGroup E] [Module ℝ E]

def Smooth (u : A.Row → E) := ∀ (r : A.Row) (φ : E →ₗ[ℝ] ℝ),
  Centered (fun t => φ (u (A.move t r) - u r))

theorem smooth_linear {J : Type} [Fintype J] (v : ℤ → J → ℝ)
    (hv : ∀ j, Centered (fun t => v t j)) (φ : (J → ℝ) →ₗ[ℝ] ℝ) :
    Centered (fun t => φ (v t)) := by
  classical
  convert Register.centerSum Finset.univ (fun j t => φ (Pi.single j 1) * v t j)
    (fun j => (hv j).scale _) using 1
  ext t
  conv => lhs; rw [← Finset.univ_sum_single (v t),map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm,← smul_eq_mul,← map_smul,← Pi.single_smul,smul_eq_mul,mul_one]

theorem vector_polynomial [FiniteDimensional ℝ E] (V : Submodule ℝ (A.Row → E))
    (hv : ∀ a, ∀ v ∈ V, (fun r => v (r+a)) ∈ V)
    (hd : ∀ u, (∀ F : Set A.Row, F.Finite → ∃ v ∈ V, ∀ a ∈ F, v a = u a) → u ∈ V)
    (v : A.Row → E) (h : ∀ a, ((fun r => v (r+a)) - v) ∈ V) :
    ∃ u, u - v ∈ V ∧ Smooth (A:=A) u := by
  let J := Fin (Module.finrank ℝ E)
  let e : E ≃ₗ[ℝ] J → ℝ := (Module.finBasis ℝ E).equivFun
  let d : Field A J →ₗ[ℝ] (A.Row → E) :=
    { toFun := fun w a => e.symm (w a)
      map_add' := fun x y => funext fun _ => map_add _ _ _
      map_smul' := fun c x => funext fun a => map_smul e.symm c (x a) }
  let W := V.comap d
  have hw : Invariant (W : Set (Field A J)) := fun a _ hb => hv a _ hb
  have he : Determined W := by
    intro u hu
    apply hd (d u)
    intro F hf
    obtain ⟨b,hb,hh⟩ := hu F hf
    exact ⟨d b,hb,fun a ha => congrArg e.symm (hh a ha)⟩
  let b : Field A J := fun r => e (v r)
  have ed : d b = v := funext fun _ => e.symm_apply_apply _
  have hb (a : A.Row) : (fun r => b (r+a)) - b ∈ W := by
    change d _ ∈ V
    rw [map_sub,ed]
    exact (show d (fun r => b (r+a)) = fun r => v (r+a) from
      funext fun _ => e.symm_apply_apply _) ▸ h a
  obtain ⟨u,hu,hh⟩ := polynomial_representative W hw he b hb
  refine ⟨d u,?_,fun r φ => ?_⟩
  · change d (u-b) ∈ V at hu
    rwa [map_sub,ed] at hu
  have hh' := smooth_linear (fun t => u (A.move t r) - u r) (hh r) (φ.comp e.symm.toLinearMap)
  simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,map_sub] using! hh'

end Curves

end Katznelson.Expressions
end
