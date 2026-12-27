module
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Filtration
public import Revision.UPLevel

/-! The group algebra, its finite free module of coordinate tests, and (16.6). -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Jets

variable {A : Register} {J : Type} [Fintype J]

abbrev R (A : Register) := AddMonoidAlgebra ℝ A.Row
abbrev M (A : Register) (J : Type) := J → R A

def z (a : A.Row) : R A := AddMonoidAlgebra.single a 1

theorem z_zero : z (0 : A.Row) = 1 := rfl
theorem z_add (a b : A.Row) : z (a+b) = z a * z b := by
  simp [z,AddMonoidAlgebra.single_mul_single]

def I (A : Register) : Ideal (R A) := Ideal.span (Set.range fun a : A.Row => z a - 1)

theorem equation16_6 (B : Submodule (R A) (M A J)) :
    ∃ m : ℕ, 0 < m ∧ B ⊓ I A ^ m • ⊤ ≤ I A • B := by
  let _ : IsNoetherianRing (R A) := Algebra.FiniteType.isNoetherianRing ℝ (R A)
  obtain ⟨k,hk⟩ := (I A).exists_pow_inf_eq_pow_smul B
  refine ⟨k+1,Nat.zero_lt_succ _,?_⟩
  rw [inf_comm,hk _ (Nat.le_succ k),show k.succ-k = 1 by omega,pow_one]
  exact Submodule.smul_le.mpr fun _ hr _ hx => Submodule.smul_mem_smul hr hx.2


theorem extend {V : Type} [AddCommGroup V] [Module ℝ V] (S T : Submodule ℝ V)
    (φ : V →ₗ[ℝ] ℝ) (h : ∀ x ∈ S ⊓ T, φ x = 0) :
    ∃ ψ : V →ₗ[ℝ] ℝ, (∀ x ∈ S, ψ x = φ x) ∧ (∀ x ∈ T, ψ x = 0) := by
  classical
  let U := S ⊔ T
  have hh (x : U) : ∃ a ∈ S, x.val - a ∈ T := by
    obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp x.property
    exact ⟨a,ha,by rw [← he,add_sub_cancel_left]; exact hb⟩
  choose a ha ht using hh
  have key (x : U) (b : V) (hb : b ∈ S) (hb' : x.val - b ∈ T) : φ (a x) = φ b := by
    have hm := T.sub_mem hb' (ht x)
    rw [sub_sub_sub_cancel_left] at hm
    exact sub_eq_zero.mp ((map_sub φ _ _).symm.trans (h _ ⟨S.sub_mem (ha x) hb,hm⟩))
  let f : U →ₗ[ℝ] ℝ :=
    { toFun := fun x => φ (a x)
      map_add' := fun x y => (key (x+y) (a x+a y) (S.add_mem (ha x) (ha y))
        (by rw [Submodule.coe_add,add_sub_add_comm]; exact T.add_mem (ht x) (ht y))).trans
          (map_add φ _ _)
      map_smul' := fun c x => (key (c • x) (c • a x) (S.smul_mem _ (ha x))
        (by rw [Submodule.coe_smul_of_tower,← smul_sub]; exact T.smul_mem _ (ht x))).trans
          (map_smul φ _ _) }
  obtain ⟨g,hg⟩ := f.exists_extend
  have he (x : U) : g x.val = φ (a x) := LinearMap.congr_fun hg x
  refine ⟨g,fun x hx => ?_,fun x hx => ?_⟩
  · let y : U := ⟨x,Submodule.mem_sup_left hx⟩
    exact (he y).trans (key y x hx (by change x-x ∈ T; simp))
  let y : U := ⟨x,Submodule.mem_sup_right hx⟩
  exact (he y).trans ((key y 0 (S.zero_mem) (by rw [sub_zero]; exact hx)).trans (map_zero _))


end Jets

end Katznelson.Expressions
end
