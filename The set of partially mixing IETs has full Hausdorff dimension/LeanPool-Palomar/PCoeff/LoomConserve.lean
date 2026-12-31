module

public import PCoeff.LoomValue
public import PCoeff.LoomExist

/-! # Conservation up to an arbitrary cut on the line -/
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


theorem Record.conserves (h : Record A B q ξ o) (ha : Disjoint A B)
    (f : ℝ → ℝ) (u : ℝ) :
    value (ξ u) f + partialSum B (f ∘ o) u = partialSum A f u := by
  obtain ⟨t,ht,he⟩ := first (A ∪ B) u
  apply walk (A ∪ B) (fun z ↦ value (ξ z) f + partialSum B (f ∘ o) z =
    partialSum A f z) ht
  · have hl : (ξ t).length = 0 := by
      have hv := (h.size t).trans (room_empty he).1.symm
      exact_mod_cast hv
    have hA : ∀ x ∈ A, t ≤ x := fun x hx ↦ he x (Finset.mem_union_left _ hx)
    have hB : ∀ x ∈ B, t ≤ x := fun x hx ↦ he x (Finset.mem_union_right _ hx)
    simp [List.length_eq_zero_iff.mp hl,value,prefix_empty hA,prefix_empty hB]
  exact fun _ _ _ hrs _ hg ↦ h.tally_step ha hrs hg f

theorem prefix_all (h : ∀ x ∈ A, x < t) (f : ℝ → ℝ) :
    partialSum A f t = ∑ a ∈ A, f a :=
  Finset.sum_congr rfl fun x hx ↦ ite_eq_left (h x hx)

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
