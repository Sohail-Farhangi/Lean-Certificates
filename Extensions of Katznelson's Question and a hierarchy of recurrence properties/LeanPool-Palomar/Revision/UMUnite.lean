module
public import Revision.UMView

/-! Countable extension of compatible window data without a compactness assumption on the vector spaces. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Curves
open NormedSpace

theorem exhaustive {I : Type} [Countable I] [Nonempty I] (F : Set I) (hf : F.Finite) :
    ∃ S : ℕ → Set I, Monotone S ∧ S 0 = F ∧ (∀ n, (S n).Finite) ∧
      ∀ i : I, ∃ n, i ∈ S n := by
  obtain ⟨f,h⟩ := exists_surjective_nat I
  refine ⟨fun n => F ∪ f '' (↑(Finset.range n) : Set ℕ),?_,by simp,
    fun n => hf.union ((Finset.range n).finite_toSet.image f),?_⟩
  · intro m n hmn i hi
    exact Set.union_subset_union Set.Subset.rfl (Set.image_mono
      (Finset.coe_subset.mpr (Finset.range_mono hmn))) hi
  intro i
  obtain ⟨n,rfl⟩ := h i
  exact ⟨n+1,Or.inr ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self _),rfl⟩⟩

theorem paste {I E : Type} (S : ℕ → Set I) (hm : Monotone S)
    (hu : ∀ i : I, ∃ n, i ∈ S n) (V : ∀ n, Set (S n → E))
    (h : ∀ n, ∀ v ∈ V n, ∃ w ∈ V (n+1), ∀ i : S n,
      w ⟨i.val,hm (Nat.le_succ _) i.property⟩ = v i)
    (v : S 0 → E) (hv : v ∈ V 0) :
    ∃ w : I → E, (∀ i : S 0, w i.val = v i) ∧
      ∀ n, (fun i : S n => w i.val) ∈ V n := by
  classical
  choose step hs he using h
  let field : ∀ n, V n := Nat.rec (motive:=fun n => V n) ⟨v,hv⟩
    (fun n b => ⟨step n b.val b.property,hs n _ b.property⟩)
  have coh (i : I) {m n : ℕ} (h : m ≤ n) (hi : i ∈ S m) :
      (field n).val ⟨i,hm h hi⟩ = (field m).val ⟨i,hi⟩ := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (he n _ (field n).property ⟨i,hm hn hi⟩).trans ih
  choose j hj using hu
  let w : I → E := fun i => (field (j i)).val ⟨i,hj i⟩
  have hw (n : ℕ) (i : S n) : w i.val = (field n).val i := by
    rcases le_total (j i.val) n with h|h
    · exact (coh i.val h (hj i.val)).symm
    exact coh i.val h i.property
  refine ⟨w,hw 0,fun n => ?_⟩
  rw [funext (hw n)]
  exact (field n).property

theorem dominated {I : Type} {S : ℕ → Set I} (hm : Monotone S)
    (hu : ∀ i : I, ∃ n, i ∈ S n) {F : Set I} (hf : F.Finite) :
    ∃ n, F ⊆ S n := by
  classical
  choose f h using hu
  exact ⟨hf.toFinset.sup f,fun i hi => hm (Finset.le_sup (f:=f)
    (hf.mem_toFinset.mpr hi)) (h i)⟩


end Curves

end Katznelson.Expressions
end
