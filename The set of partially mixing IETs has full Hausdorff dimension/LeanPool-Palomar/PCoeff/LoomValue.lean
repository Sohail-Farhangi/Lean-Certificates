module

public import PCoeff.LoomRoom
public import PCoeff.LoomStart

/-! # Conservation of arbitrary weights of the open origins -/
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


def value (X : List ℝ) (f : ℝ → ℝ) := (X.map f).sum

theorem Splice.total (h : Splice t y X Y) (f : ℝ → ℝ) : value Y f = value X f + f y := by
  obtain ⟨H,K,_,rfl,rfl⟩ := h
  simp only [value,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  ring

theorem Record.tally_step (h : Record A B q ξ o) (ha : Disjoint A B)
    (ht : t < u) (hg : Gap (A ∪ B) t u) (f : ℝ → ℝ)
    (hv : value (ξ t) f + partialSum B (f ∘ o) t = partialSum A f t) :
    value (ξ u) f + partialSum B (f ∘ o) u = partialSum A f u := by
  rw [prefix_step (hg.subset Finset.subset_union_right) ht,
    prefix_step (hg.subset Finset.subset_union_left) ht]
  by_cases hA : t ∈ A
  · rw [ite_eq_left hA,ite_eq_right (Finset.disjoint_left.mp ha hA),
      (h.push t u ht hg hA).total]
    linarith only [hv]
  rw [ite_eq_right hA]
  by_cases hB : t ∈ B
  · rw [ite_eq_left hB,Function.comp_apply]
    linarith only [hv,(h.pop t u ht hg hB).total f]
  rw [ite_eq_right hB,← h.wait t u ht hg hA hB,add_zero,add_zero,hv]

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
