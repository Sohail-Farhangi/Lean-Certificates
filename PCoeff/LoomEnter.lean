module

public import PCoeff.LoomFresh

/-! # Entrance of the distinguished interval -/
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


theorem narrow (hg : Gap (insert P.lo A ∪ insert P.hi B) t u) : Gap (A ∪ B) t u := by
  refine hg.subset ?_
  intro z hz
  rcases Finset.mem_union.mp hz with h|h
  · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h)
  exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h)

theorem Fresh.enter (h : Fresh P A B) (hr : Record A B q ξ o)
    (hu : P.lo < u) (hg : Gap (insert P.lo A ∪ insert P.hi B) P.lo u) (w : Bool) :
    Splice (expand w P A B q P.lo) P.lo (grow w P ξ P.lo) (grow w P ξ u) := by
  have hv := hg P.hi (Finset.mem_union_right _ (Finset.mem_insert_self ..)) P.lt
  have he := hr.wait P.lo u hu (narrow hg)
    (fun h' ↦ h.lo (Finset.mem_union_left _ h')) (fun h' ↦ h.lo (Finset.mem_union_right _ h'))
  rw [expand,ite_eq_left (Or.inl rfl),← hr.size,grow,grow,addTip,addTip,
    ite_eq_right (fun g ↦ (lt_irrefl _) g.1),ite_eq_left ⟨hu,hv⟩,← he]
  exact tip_splice ..

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
