module
public import Revision.XKZVotes

/-! Almost opposite binary words have opposite majorities away from the
middle layers; the bound depends only on the number of exceptional columns. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence.Kriz
open Finset
open Filter Topology Function
open TopologicalSpace

open Hamming
variable {m d : ℕ}

theorem turns {u v : Word m 2} (h : arc 1 d u v) (hg : (2*d:ℤ) < |gap u|) :
    majority v = majority u + 1 := by
  let E := univ.filter fun i => v i - u i ≠ 1
  change E.card ≤ d at h
  have small : lights u ∩ lights v ⊆ E := by
    intro i hi
    simp only [lights,mem_inter,mem_filter,mem_univ,true_and] at hi
    simp [E,hi.1,hi.2]
  have big : (univ : Finset (Fin m)) ⊆ lights u ∪ lights v ∪ E := by
    intro i hi
    simp only [lights,mem_union,E,mem_filter,mem_univ,true_and]
    exact (show ∀ a b : ZMod 2, (a = 1 ∨ b = 1) ∨ b - a ≠ 1 by decide) _ _
  have h₁ := (card_le_card big).trans (card_union_le _ _)
  rw [card_univ,Fintype.card_fin] at h₁
  have h₂ := (card_le_card small).trans h
  have h₃ := card_union_add_card_inter (lights u) (lights v)
  have h₄ := card_le_univ (lights u ∪ lights v)
  rw [Fintype.card_fin] at h₄
  have he := (lt_abs.mp hg)
  unfold majority
  unfold gap at *
  split_ifs <;> first | omega | decide

theorem arc_add {u v : Word m 2} (h : arc 1 d u v) (z : Word m 2) :
    arc 1 d z (z+(v-u)) := by
  simpa [arc] using h

end Katznelson.Correspondence.Kriz
end
