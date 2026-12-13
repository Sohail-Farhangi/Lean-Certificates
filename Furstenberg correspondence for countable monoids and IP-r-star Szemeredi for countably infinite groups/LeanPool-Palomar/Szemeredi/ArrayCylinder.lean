module
public import Szemeredi.GraphGenerator

/-! # Finite rectangular cylinders generate the countable array law -/

@[expose] public section
noncomputable section

open MeasureTheory Set MeasurableSpace

namespace Szemeredi.Graph

def cylinders (J Y : Type) [MeasurableSpace Y] : Set (Set (J → Y)) :=
  {S | ∃ (I : Finset J) (A : I → Set Y), (∀ i, MeasurableSet (A i)) ∧
    S = {x | ∀ i : I, x i.val ∈ A i}}

theorem cylinders_gen {J Y : Type} [MeasurableSpace Y] : Generator (cylinders J Y) := by
  classical
  refine ⟨le_antisymm ?_ ?_,?_,?_⟩
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply generateFrom_le
    rintro _ ⟨i,A,ha,rfl⟩
    refine measurableSet_generateFrom ⟨{i},fun _ => A,fun _ => ha,?_⟩
    ext x
    simp
  · apply generateFrom_le
    rintro _ ⟨I,A,ha,rfl⟩
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => (ha i).preimage (measurable_pi_apply _)
  · rintro _ ⟨I,A,ha,rfl⟩ _ ⟨L,B,hb,rfl⟩ _
    let U := I ∪ L
    let a := fun i : U => if h : i.val ∈ I then A ⟨i.val,h⟩ else univ
    let b := fun i : U => if h : i.val ∈ L then B ⟨i.val,h⟩ else univ
    have ma : ∀ i, MeasurableSet (a i) := fun i => by unfold a; split <;> simp [ha]
    have mb : ∀ i, MeasurableSet (b i) := fun i => by unfold b; split <;> simp [hb]
    refine ⟨U,fun i => a i ∩ b i,fun i => (ma i).inter (mb i),?_⟩
    ext x
    constructor
    · rintro ⟨h₁,h₂⟩ i
      constructor
      · unfold a; split
        · exact h₁ _
        · trivial
      · unfold b; split
        · exact h₂ _
        · trivial
    · intro h
      constructor
      · intro i
        have t := (h ⟨i.val,Finset.mem_union.mpr (Or.inl i.prop)⟩).1
        simpa [a,i.prop] using t
      · intro i
        have t := (h ⟨i.val,Finset.mem_union.mpr (Or.inr i.prop)⟩).2
        simpa [b,i.prop] using t
  · exact ⟨∅,fun _ => univ,fun _ => .univ,by ext; simp⟩

end Szemeredi.Graph
