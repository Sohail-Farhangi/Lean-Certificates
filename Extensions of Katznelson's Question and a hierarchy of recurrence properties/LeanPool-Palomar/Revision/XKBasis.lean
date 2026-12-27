module
public import Revision.XKShape

/-! Complementary finite sums have degree one. Exponentiating a shape puts it in the corresponding cube group. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression

variable {I : Type} [DecidableEq I]
theorem one_bit (i : I) (k : ℤ) : Shape 1 (fun A : Finset I => if i ∈ A then 0 else k) := by
  have he : (fun A : Finset I => if i ∈ A then 0 else k) =
      (fun _ => k) + bit {i} (-k) := by
    funext A
    by_cases hi : i ∈ A <;> simp [hi,bit]
  rw [he]
  exact (Shape.constant _ _).add (.face _ _ (by simp))

theorem omitted (n : I → ℤ) (D : Finset I) :
    Shape 1 (fun A : Finset I => ∑ i ∈ D, if i ∈ A then 0 else n i) := by
  induction D using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Shape.constant 1 (I:=I) 0
  | @insert i D hi ih =>
    simp only [Finset.sum_insert hi]
    exact (one_bit i (n i)).add ih

variable {G : Type} [Group G] [TopologicalSpace G] [Fintype I]
theorem embed_shape (S : Tower G) (r : ℕ) (a : G) {f : Finset I → ℤ} (hf : Shape r f) :
    (fun A => a ^ f A) ∈ cube S r (∅ : Finset I) := by
  induction hf with
  | face A k h =>
    have he : (fun U => a ^ bit A k U) = mask A (a^k) := by
      funext U
      by_cases hh : A ⊆ U <;> simp [bit,mask_value,hh]
    rw [he]
    exact on_piece S r (k:=0) (by simp [S.begin']) (by simp) (by simpa using h)
  | add _ _ ih ig =>
    simp only [Pi.add_apply,zpow_add]
    exact (cube S r ∅).mul_mem ih ig


end Katznelson.RightGroup
end
