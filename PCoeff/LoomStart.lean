module

public import PCoeff.LoomAction
public import PCoeff.LoomStream

/-! # Starting the process to the left of all changes -/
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


theorem first (A : Finset ℝ) (u : ℝ) : ∃ t, t ≤ u ∧ ∀ a ∈ A, t ≤ a := by
  obtain ⟨t,_,ht⟩ := (insert u A).exists_min_image id (Finset.insert_nonempty _ _)
  exact ⟨t,ht _ (Finset.mem_insert_self ..),fun a ha ↦ ht _ (Finset.mem_insert_of_mem ha)⟩

theorem prefix_empty (ht : ∀ x ∈ A, t ≤ x) (f : ℝ → ℝ) : partialSum A f t = 0 :=
  Finset.sum_eq_zero fun x hx ↦ ite_eq_right (ht x hx).not_gt

theorem room_empty (ht : ∀ x ∈ A ∪ B, t ≤ x) : Room A B t [] := by
  have hl : ∀ x ∈ A, t ≤ x := fun x hx ↦ ht x (Finset.mem_union_left _ hx)
  have hr : ∀ x ∈ B, t ≤ x := fun x hx ↦ ht x (Finset.mem_union_right _ hx)
  simp [Room,load,tally,prefix_empty hl,prefix_empty hr]

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
