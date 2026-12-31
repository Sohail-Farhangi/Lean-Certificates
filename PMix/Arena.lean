module

public import PMix.Ends
public import PMix.ReversalPaths
public import Mathlib.Data.List.Permutation
public import Mathlib.Tactic.Choose
public import Mathlib.Order.Bounds.Basic

/-! # Uniform access within the Rauzy graph of reversal

A single bound on path length suffices both to get back to the given
vertex and to expose any requested label. No assertion of free choice
of widths is used at this stage.
-/
@[expose] public section
noncomputable section
open Finset Set
namespace PMix.Rauzy

variable {α : Type*} {r p q : Rows α}

def Reach (r p : Rows α) : Prop := ∃ l, Walk r l p

theorem reach_self (r : Rows α) : Reach r r := ⟨[],.nil _⟩

theorem Reach.step (h : Reach r p) {e : Arrow α} (he : Step p e q) : Reach r q := by
  obtain ⟨_,hw⟩ := h
  exact ⟨_,hw.append (.cons he (.nil _))⟩

theorem Reach.valid (h : Reach r p) (hr : r.Valid) : p.Valid :=
  h.choose_spec.valid hr

def Short (r p : Rows α) (N : ℕ) := ∃ l, Walk r l p ∧ l.length ≤ N

structure Arena (r : Rows α) (N : ℕ) : Prop where
  valid : r.Valid
  play : ∃ a b, a ≠ b ∧ Ends r a b
  home : ∀ p, Reach r p → Short p r N
  showAt : ∀ p, Reach r p → ∀ i, ∃ q b, Short p q N ∧ Ends q i b

theorem Walk.perm {l : List (Arrow α)} (h : Walk p l q) :
    p.top.Perm q.top ∧ p.bottom.Perm q.bottom := by
  induction h with
  | nil => exact ⟨List.Perm.refl _,List.Perm.refl _⟩
  | cons he _ ih => exact ⟨he.perm.1.trans ih.1,he.perm.2.trans ih.2⟩

theorem reach_finite (r : Rows α) : {p | Reach r p}.Finite := by
  let t : Set (List α) := {s | s ∈ r.top.permutations}
  let b : Set (List α) := {s | s ∈ r.bottom.permutations}
  have ht : t.Finite := List.finite_toSet _
  have hb : b.Finite := List.finite_toSet _
  apply ((ht.prod hb).image (fun z ↦ Rows.mk z.1 z.2)).subset
  rintro p ⟨l,hl⟩
  exact ⟨⟨p.top,p.bottom⟩,⟨List.mem_permutations.mpr hl.perm.1.symm,
    List.mem_permutations.mpr hl.perm.2.symm⟩,rfl⟩

theorem arena_of_access [Finite α] (hr : r.Valid)
    (hs : ∃ a b, a ≠ b ∧ Ends r a b)
    (h : ∀ i, ∃ q b, Reach r q ∧ Ends q i b) : ∃ N, Arena r N := by
  classical
  have : Finite {p | Reach r p} := (reach_finite r).to_subtype
  have hh : ∀ p : {p | Reach r p}, ∃ k, Walk p.val k r := fun p ↦
    p.property.choose_spec.reverse
  choose k hk using hh
  choose q b l hq using h
  let u (i : α) := (l i).choose
  obtain ⟨J,hJ⟩ := (Set.finite_range (fun p ↦ (k p).length)).bddAbove
  obtain ⟨L,hL⟩ := (Set.finite_range (fun i ↦ (u i).length)).bddAbove
  refine ⟨J+L,hr,hs,?_,?_⟩
  · intro p hp
    exact ⟨_,hk ⟨p,hp⟩,le_trans (hJ ⟨⟨p,hp⟩,rfl⟩) (Nat.le_add_right _ _)⟩
  · intro p hp i
    refine ⟨q i,b i,⟨k ⟨p,hp⟩ ++ u i,(hk ⟨p,hp⟩).append ((l i).choose_spec),?_⟩,hq i⟩
    rw [List.length_append]
    exact Nat.add_le_add (hJ ⟨⟨p,hp⟩,rfl⟩) (hL ⟨i,rfl⟩)

end PMix.Rauzy

namespace PMix.Reversal

open PMix.Rauzy

theorem reversal_arena {n : ℕ} (hn : 0 < n) : ∃ N, Arena (reversal n) N := by
  have h : Ends (reversal n) (Fin.last n) 0 := by
    have he : (increasing n).reverse = descending 0 ++ [0] := by
      rw [increasing_at 0]
      simp [before,show Finset.Iio (0 : Fin (n+1)) = ∅ from
        Finset.eq_empty_of_forall_notMem fun i hi ↦ (Fin.not_lt_zero i) (Finset.mem_Iio.mp hi)]
    exact ⟨.top,_,_,(Rows.mk.injEq _ _ _ _).mpr ⟨increasing_last n,he⟩⟩
  apply arena_of_access (reversal_valid n) ⟨_,_,by simp; omega,h⟩
  intro i
  rcases (Fin.le_last i).eq_or_lt with he|hl
  · subst i
    exact ⟨_,_,reach_self _,h⟩
  · refine ⟨rotated i,Fin.last n,⟨_,walk_topStart i⟩,?_⟩
    exact ⟨.bottom,_,_,(Rows.mk.injEq _ _ _ _).mpr ⟨increasing_last n,rotated_last hl⟩⟩

end PMix.Reversal
