module
public import Revision.XIExtend
public import Mathlib.RingTheory.Localization.Away.Basic

/-! Pass from a module span on a principal open set to a multiple in the original span. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {J K A B : Type} [CommRing A] [CommRing B] [Algebra A B]
def liftVector (B : Type) [CommRing B] [Algebra A B] (v : J → A) : J → B :=
  fun j => algebraMap A B (v j)

theorem clear_local (D : A) [IsLocalization.Away D B] (V : K → J → A) (x : J → B)
    (h : x ∈ Submodule.span B (Set.range fun k => liftVector B (V k))) :
    ∃ (n : ℕ) (z : J → A), z ∈ Submodule.span A (Set.range V) ∧
      ∀ j, algebraMap A B (z j) = algebraMap A B D ^ n * x j := by
  let S := Submodule.span A (Set.range V)
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨k,rfl⟩ := hv
    exact ⟨0,V k,Submodule.subset_span ⟨k,rfl⟩,by simp [liftVector]⟩
  | zero => exact ⟨0,0,S.zero_mem,by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨n,a,ha,ea⟩ := hu
    obtain ⟨m,b,hb,eb⟩ := hv
    refine ⟨n+m,D^m • a + D^n • b,S.add_mem (S.smul_mem _ ha) (S.smul_mem _ hb),?_⟩
    intro j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,map_pow,ea,eb,pow_add]
    ring
  | smul r u _ hu =>
    obtain ⟨n,a,ha,ea⟩ := hu
    obtain ⟨m,b,hb⟩ := IsLocalization.Away.surj D r
    refine ⟨n+m,b • a,S.smul_mem _ ha,?_⟩
    intro j
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,ea,← hb,pow_add]
    ring


end Katznelson.Substitutions
end
