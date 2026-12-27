module
public import Revision.XISequence

/-! The algebraic criterion for annihilating a weighted orbit by an affine combination. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} [Fintype I]
def differences (g : R) (w : I → ℕ) (p : M I) :=
  Submodule.span ℚ {q | ∃ f, Allowed g f ∧ q = act w f p - p}

variable {g : R} {w : I → ℕ} {p q : M I}

theorem difference {f : R} (hf : Allowed g f) (w : I → ℕ) (p : M I) :
    act w f p - p ∈ differences g w p := Submodule.subset_span ⟨f,hf,rfl⟩

theorem diff_effect (m : Mix g) (w : I → ℕ) (p : M I) :
    m.effect w p - p ∈ differences g w p := by
  induction m with
  | single f hf => exact difference hf _ _
  | join s a b c ha hb hc =>
    change a.effect w p + s • (b.effect w p - c.effect w p) - p ∈ differences g w p
    have h := (differences g w p).add_mem ha
      ((differences g w p).smul_mem s ((differences g w p).sub_mem hb hc))
    rwa [sub_sub_sub_cancel_right,sub_add_eq_add_sub] at h

theorem effected (h : q ∈ differences g w p) : ∃ m : Mix g, m.effect w p = p+q := by
  induction h using Submodule.span_induction with
  | mem y h =>
    obtain ⟨f,hf,rfl⟩ := h
    exact ⟨.single f hf,(add_sub_cancel ..).symm⟩
  | zero => exact ⟨.unit _,by rw [Mix.neutral,add_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨m,hm⟩ := hx
    obtain ⟨n,hn⟩ := hy
    refine ⟨.join 1 m n (.unit g),?_⟩
    change m.effect w p + (1:ℚ) • (n.effect w p - (Mix.unit g).effect w p) = _
    rw [hm,hn,Mix.neutral,one_smul,add_sub_cancel_left,add_assoc]
  | smul s x _ hx =>
    obtain ⟨m,hm⟩ := hx
    refine ⟨.join s (.unit g) m (.unit g),?_⟩
    change (Mix.unit g).effect w p + s • (m.effect w p - (Mix.unit g).effect w p) = _
    rw [hm,Mix.neutral,add_sub_cancel_left]

theorem annihilate {m : Mix g} (h : m.effect w p ∈ differences g w p) :
    ∃ n : Mix g, n.effect w p = 0 := by
  have hh := (differences g w p).sub_mem (diff_effect m w p) h
  rw [sub_right_comm,sub_self,zero_sub] at hh
  simpa using effected hh


end Katznelson.Substitutions
end
