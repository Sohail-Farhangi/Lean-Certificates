module

public import PCoeff.NoHit
public import PCoeff.Window

/-! # From marked windows to genuinely safe words -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Rare

open Pressure
variable {ι X : Type*} (W : Window ι X) {j n i : ℕ}

def block (n : ℕ) (i : ℤ) (x : X) : Word ι n :=
  fun a ↦ W.letters x (i + a.val)

def mark (j i : ℕ) : Set X := {x | W.possible j (block W (2*j+1) ((i:ℤ) - j) x)}

def ambig (j i : ℕ) : Set X := {x | block W (2*j+1) ((i:ℤ) - j) x ∈ W.bad j}

def survive (n : ℕ) : Set X := {x | block W n 0 x ∈ W.safe n}

def edge (j n : ℕ) : Finset ℕ := Finset.range j ∪ Finset.Ico (n-j) n

theorem edge_card (j n : ℕ) : (edge j n).card ≤ 2*j := by
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_range,Nat.card_Ico]
  omega

theorem survive_upper (j n : ℕ) : survive W n ⊆
    avoid (mark W j) n ∪ ⋃ i ∈ Finset.range n, ambig W j i := by
  intro x hx
  by_cases h : x ∈ avoid (mark W j) n
  · exact Or.inl h
  change ¬ ∀ i < n, x ∉ mark W j i at h
  push Not at h
  obtain ⟨i,hi,hi'⟩ := h
  refine Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,hi',?_⟩)
  intro hf
  have hhit := hf.2 x (i-j : ℤ) (fun _ ↦ rfl)
  exact hx x 0 (fun _ ↦ rfl) i hi (by simpa using hhit)

theorem survive_lower (j n : ℕ) : avoid (mark W j) n ⊆
    survive W n ∪ ⋃ i ∈ edge j n, mark W 0 i := by
  intro x hx
  by_cases h : x ∈ survive W n
  · exact Or.inl h
  change ¬ ∀ y l, Reads W.letters y l (block W n 0 x) →
    ∀ i : ℕ, i < n → ¬ W.hit y (l+i) at h
  push Not at h
  obtain ⟨y,l,hr,i,hi,hh⟩ := h
  have hwin : ∀ b : ℕ, b ≤ i → i + b < n → x ∈ mark W b i := by
    intro b hb hbi
    refine ⟨y,l+(i:ℤ)-b,?_,by simpa using hh⟩
    intro a
    have h := hr ⟨i-b+a.val,by omega⟩
    dsimp [block] at h ⊢
    convert h using 2 <;> omega
  by_cases he : i ∈ edge j n
  · exact Or.inr (mem_iUnion₂.mpr ⟨i,he,hwin 0 (by omega) (by omega)⟩)
  simp only [edge,Finset.mem_union,Finset.mem_range,Finset.mem_Ico] at he
  exact (hx i hi (hwin j (by omega) (by omega))).elim

end Rare
end PMix.Fixed
