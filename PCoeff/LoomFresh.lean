module

public import PCoeff.LoomGrow

/-! # Elementary consequences of fresh exterior endpoints -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}

namespace PrismPair
variable {L J : ℝ}

open scoped Classical
variable {P Q : Span} {D E R : Finset Span}

namespace Loom
variable {A B C F G : Finset ℝ} {q q' o o' : ℝ → ℝ} {ξ η : ℝ → List ℝ}
  {X Y Z H : List ℝ}

variable {w : Bool}


theorem Fresh.out (h : Fresh P A B) (ht : t ∈ A ∪ B) :
    t ≠ P.lo ∧ t ≠ P.hi :=
  ⟨fun he ↦ h.lo (he ▸ ht),fun he ↦ h.hi (he ▸ ht)⟩

theorem Fresh.apart (h : Fresh P A B) (ha : Disjoint A B) :
    Disjoint (insert P.lo A) (insert P.hi B) := by
  refine Finset.disjoint_left.mpr ?_
  intro t h₁ h₂
  rcases Finset.mem_insert.mp h₁ with rfl|h₁ <;> rcases Finset.mem_insert.mp h₂ with h₂|h₂
  · exact P.lt.ne h₂
  · exact h.lo (Finset.mem_union_right _ h₂)
  · exact (h.out (Finset.mem_union_left _ h₁)).2 h₂
  exact Finset.disjoint_left.mp ha h₁ h₂

theorem Fresh.closed (h : Fresh P A B) (hc : Closed A B) :
    Closed (insert P.lo A) (insert P.hi B) := by
  obtain ⟨t,ht,hf⟩ := hc
  let y := max t P.hi + 1
  have h₁ : t < y := (le_max_left ..).trans_lt (lt_add_one _)
  have h₂ : P.hi < y := (le_max_right ..).trans_lt (lt_add_one _)
  have h₃ (C : Finset ℝ) (he : C ⊆ A ∪ B) : tally C y = tally C t := by
    have he' : ∀ x ∈ C, x < t := fun x hx ↦ ht x (he hx)
    rw [tally,tally,prefix_all he',prefix_all (fun x hx ↦ (he' x hx).trans h₁)]
  refine ⟨y,?_,?_⟩
  · intro x hx
    simp only [Finset.mem_union,Finset.mem_insert] at hx
    rcases hx with (rfl|hx)|(rfl|hx)
    · exact P.lt.trans h₂
    · exact (ht x (Finset.mem_union_left _ hx)).trans h₁
    · exact h₂
    exact (ht x (Finset.mem_union_right _ hx)).trans h₁
  rw [h.mass,drift_eq,ite_eq_right (fun he ↦ h₂.not_ge he.2),add_zero,load,
    h₃ A Finset.subset_union_left,h₃ B Finset.subset_union_right]
  exact hf

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
