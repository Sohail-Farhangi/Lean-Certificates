module
public import Revision.UARing

/-! Extending invariant functionals to a finite jet. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Jets
variable {A : Register} {J : Type} [Fintype J]

omit [Fintype J] in
theorem kill {B : Submodule (R A) (M A J)} (φ : M A J →ₗ[ℝ] ℝ)
    (h : ∀ (a : A.Row) (b : M A J), b ∈ B → φ (z a • b) = φ b) :
    ∀ u ∈ I A • B, φ u = 0 := by
  intro u hu
  have ha (r : R A) (hr : r ∈ I A) : ∀ b ∈ B, φ (r • b) = 0 := by
    induction hr using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a,rfl⟩ := hx
      intro b hb
      rw [sub_smul,one_smul,map_sub,h a b hb,sub_self]
    | zero => simp
    | add x y _ _ hx hy =>
      intro b hb
      rw [add_smul,map_add,hx _ hb,hy _ hb,add_zero]
    | smul r x _ hx =>
      intro b hb
      rw [smul_eq_mul,mul_comm,mul_smul]
      exact hx _ (B.smul_mem r hb)
  exact Submodule.smul_induction_on hu ha (fun x y hx hy => by rw [map_add,hx,hy,add_zero])

theorem jet (B : Submodule (R A) (M A J)) (φ : M A J →ₗ[ℝ] ℝ)
    (h : ∀ (a : A.Row) (b : M A J), b ∈ B → φ (z a • b) = φ b) :
    ∃ (m : ℕ) (ψ : M A J →ₗ[ℝ] ℝ), 0 < m ∧
      (∀ b ∈ B, ψ b = φ b) ∧ (∀ u ∈ I A ^ m • (⊤ : Submodule (R A) (M A J)), ψ u = 0) := by
  obtain ⟨m,hm,hb⟩ := equation16_6 B
  obtain ⟨ψ,he,hψ⟩ := extend (B.restrictScalars ℝ)
    ((I A ^ m • (⊤ : Submodule (R A) (M A J))).restrictScalars ℝ) φ
    (fun _ hu => kill φ h _ (hb hu))
  exact ⟨m,ψ,hm,he,hψ⟩

end Jets

end Katznelson.Expressions
end
