module
public import Witness.DegreeAlgebra
public import Witness.Rich

/-! Infinite disjoint block sequences, viewed as maps on finite sets. -/
@[expose] public section
noncomputable section
namespace Witness
open Finset
open scoped Function

def Blocks.ofSeq (b : ℕ → Block) (hn : ∀ i, (b i).Nonempty) (hd : Pairwise (Disjoint on b)) :
    Blocks where
  run E := E.biUnion b
  empty := by simp
  union D E := by
    ext x
    simp only [mem_biUnion,mem_union]
    constructor
    · rintro ⟨i,hi|hi,hx⟩
      · exact .inl ⟨i,hi,hx⟩
      · exact .inr ⟨i,hi,hx⟩
    · rintro (⟨i,hi,hx⟩|⟨i,hi,hx⟩)
      · exact ⟨i,.inl hi,hx⟩
      · exact ⟨i,.inr hi,hx⟩
  disj := by
    intro D E h
    rw [disjoint_biUnion_left]
    intro i hi
    rw [disjoint_biUnion_right]
    exact fun j hj => hd (fun e => disjoint_left.mp h hi (e.symm ▸ hj))
  pos := by
    rintro D ⟨i,hi⟩
    exact biUnion_nonempty.mpr ⟨i,hi,hn i⟩

theorem block_stream {P : ℕ → Block → Block → Prop}
    (h : ∀ (j : ℕ) (D : Block), ∃ E : Block, E.Nonempty ∧ Disjoint E D ∧ P j D E) :
    ∃ b : Blocks, ∀ j, P j (b (range j)) (b {j}) := by
  classical
  choose f hf using h
  let t : ℕ → Block := Nat.rec ∅ (fun i D => D ∪ f i D)
  let b := fun i => f i (t i)
  have ht (j : ℕ) : (range j).biUnion b = t j := by
    induction j with
    | zero => simp [t]
    | succ j ih =>
      rw [range_add_one,biUnion_insert,ih,union_comm]
  have hh (i j : ℕ) (hij : i < j) : Disjoint (b i) (b j) := by
    have hi : b i ⊆ t j := by
      rw [← ht]
      exact subset_biUnion_of_mem b (mem_range.mpr hij)
    exact (hf j (t j)).2.1.symm.mono_left hi
  have hd : Pairwise (Disjoint on b) := by
    intro i j hne
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact hh i j hl
    · exact (hh j i hl).symm
  refine ⟨Blocks.ofSeq b (fun i => (hf i (t i)).1) hd,?_⟩
  intro j
  change P j ((range j).biUnion b) (({j} : Block).biUnion b)
  rw [ht,singleton_biUnion]
  exact (hf j (t j)).2.2

variable {L : Type} [AddCommGroup L]

def regroup (b : Blocks) (l : ℕ → L) (i : ℕ) : L := lab l (b {i})

theorem regroup_lab (b : Blocks) (l : ℕ → L) (E : Block) :
    lab (regroup b l) E = lab l (b E) := by
  induction E using Finset.induction_on with
  | empty => simp [lab,b.empty]
  | @insert i E hi ih =>
    rw [← singleton_union,lab_union (by simpa),b.union,lab_union (b.disj (by simpa)), ih]
    simp [lab,regroup]

theorem Blocks.mono (b : Blocks) {D E : Block} (h : D ⊆ E) : b D ⊆ b E := by
  have a := b.union D E
  rw [union_eq_right.mpr h] at a
  exact union_eq_right.mp a.symm
end Witness
