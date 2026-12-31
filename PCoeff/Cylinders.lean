module

public import PCoeff.Edges

/-! # The coordinate intervals used in the probability argument -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Rare

open Pressure
variable {ι X : Type*} (W : Window ι X) {j n i : ℕ}

def Cylinder (L : X → ℤ → ι) (a b : ℤ) (U : Set X) : Prop :=
  ∀ x y, (∀ i, a ≤ i → i ≤ b → L x i = L y i) → x ∈ U → y ∈ U

theorem cyl_mark (i j : ℕ) :
    Cylinder W.letters ((i:ℤ)-j) (i+j) (mark W j i) := by
  intro x y he h
  have h' : block W (2*j+1) ((i:ℤ)-j) x = block W (2*j+1) ((i:ℤ)-j) y := by
    funext a
    exact he _ (by omega) (by omega)
  change W.possible j (block W _ _ y)
  rwa [← h']

theorem cyl_avoid (n j : ℕ) :
    Cylinder W.letters (-(j:ℤ)) ((n:ℤ)-1+j) (avoid (mark W j) n) := by
  intro x y he h i hi hy
  apply h i hi
  apply cyl_mark W i j y x _ hy
  intro a ha hb
  exact (he a (by omega) (by omega)).symm

theorem cyl_survive (n : ℕ) :
    Cylinder W.letters 0 ((n:ℤ)-1) (survive W n) := by
  intro x y he h
  have h' : block W n 0 x = block W n 0 y := by
    funext a
    exact he _ (by omega) (by omega)
  change block W n 0 y ∈ W.safe n
  rwa [← h']

theorem mark_zero (i j : ℕ) : mark W j i ⊆ mark W 0 i := by
  rintro x ⟨y,l,hr,hh⟩
  refine ⟨y,l+j,?_,by simpa using hh⟩
  intro a
  have h := hr ⟨j,by omega⟩
  dsimp [block] at h ⊢
  convert h using 2 <;> omega

theorem mark_inc (i j : ℕ) : {x | W.hit x i} ⊆ mark W j i := by
  intro x hx
  exact ⟨x,(i:ℤ)-j,fun _ ↦ rfl,by simpa using hx⟩

theorem mark_bound (i j : ℕ) :
    mark W j i ⊆ {x | W.hit x i} ∪ ambig W j i := by
  intro x hx
  by_cases h : W.hit x i
  · exact Or.inl h
  refine Or.inr ⟨hx,fun hf ↦ h ?_⟩
  simpa using hf.2 x ((i:ℤ)-j) (fun _ ↦ rfl)

end Rare
end PMix.Fixed
