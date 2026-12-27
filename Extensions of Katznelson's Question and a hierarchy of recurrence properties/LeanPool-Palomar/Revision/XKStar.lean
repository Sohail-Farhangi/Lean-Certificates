module
public import Revision.XKStream

/-! Finite intersection property for sets meeting every IP set of integers, with compact uniformization. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression

def DenseFS (P : ℤ → Prop) := ∀ a : Stream' ℤ, ∃ n, Hindman.FS a n ∧ P n

theorem DenseFS.every {P : ℤ → Prop} (h : ∀ n, P n) : DenseFS P :=
  fun a => ⟨_,Hindman.FS.head a,h _⟩

theorem DenseFS.both {P Q : ℤ → Prop} (hp : DenseFS P) (hq : DenseFS Q) :
    DenseFS (fun n => P n ∧ Q n) := by
  intro a
  by_contra! h
  let D : Set (Set ℤ) := {{n | ¬ P n}, {n | ¬ Q n}}
  have ht : D.Finite := by simp [D]
  obtain ⟨C,hC,b,hb⟩ := Hindman.FS_partition_regular a D ht (by
    intro n hn
    simp only [D,Set.sUnion_insert,Set.sUnion_singleton,Set.mem_union,Set.mem_ofPred_eq]
    exact or_iff_not_imp_left.mpr (fun e => h n hn (not_not.mp e)))
  simp only [D,Set.mem_insert_iff,Set.mem_singleton_iff] at hC
  rcases hC with rfl | rfl
  · obtain ⟨n,hn,h'⟩ := hp b
    exact hb n hn h'
  obtain ⟨n,hn,h'⟩ := hq b
  exact hb n hn h'

theorem DenseFS.finite {I : Type} (D : Finset I) (P : I → ℤ → Prop)
    (hp : ∀ i ∈ D, DenseFS (P i)) : DenseFS (fun n => ∀ i ∈ D, P i n) := by
  classical
  induction D using Finset.induction_on with
  | empty => exact .every (by simp)
  | @insert i D hi ih =>
    simp only [Finset.forall_mem_insert] at hp ⊢
    exact hp.1.both (ih hp.2)


end Katznelson.RightGroup
end
