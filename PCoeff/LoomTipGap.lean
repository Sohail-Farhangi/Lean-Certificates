module

public import PCoeff.LoomGrow

/-! # Adding a tip does not change any interior update except for its index -/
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


theorem local_splice (h : Splice r a X Y) (w : Bool) (P : Span) (t : ℝ) :
    Splice (r + drift w P t) a (addTip w P t X) (addTip w P t Y) := by
  rw [drift,drift_eq,addTip,addTip]
  by_cases ht : P.lo < t ∧ t ≤ P.hi
  · rw [ite_eq_left ht,ite_eq_left ht,ite_eq_left ht]
    cases w
    · simpa [tip] using h.extend P.lo
    simpa [tip] using h.prepend P.lo
  simp [ht,h]

theorem gap_tip (hg : Gap (insert P.lo A ∪ insert P.hi B) t u) (ht : t < u)
    (hl : t ≠ P.lo) (hh : t ≠ P.hi) (w : Bool) (X : List ℝ) :
    addTip w P u X = addTip w P t X := by
  have he : P.lo < u ∧ u ≤ P.hi ↔ P.lo < t ∧ t ≤ P.hi := by
    constructor
    · intro h
      refine ⟨hl.lt_or_gt.resolve_left fun hn ↦ h.1.not_ge (hg _ ?_ hn),ht.le.trans h.2⟩
      exact Finset.mem_union_left _ (Finset.mem_insert_self ..)
    intro h
    exact ⟨h.1.trans ht,hg _ (Finset.mem_union_right _ (Finset.mem_insert_self ..))
      (lt_of_le_of_ne h.2 hh)⟩
  simp only [addTip,he]

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
