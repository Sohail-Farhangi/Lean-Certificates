module

public import PCoeff.LoomEnter
public import PCoeff.LoomTipGap

/-! # Exit of the distinguished interval and preservation of gaps -/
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


theorem Fresh.exit (h : Fresh P A B) (hr : Record A B q ξ o)
    (hu : P.hi < u) (hg : Gap (insert P.lo A ∪ insert P.hi B) P.hi u) (w : Bool) :
    Splice (expand w P A B q P.hi) (stretch P o P.hi)
      (grow w P ξ u) (grow w P ξ P.hi) := by
  have he := hr.wait P.hi u hu (narrow hg)
    (fun h' ↦ h.hi (Finset.mem_union_left _ h')) (fun h' ↦ h.hi (Finset.mem_union_right _ h'))
  rw [expand,ite_eq_left (Or.inr rfl),stretch,ite_eq_left rfl,← hr.size,grow,grow,addTip,addTip,
    ite_eq_right (fun g ↦ hu.not_ge g.2),ite_eq_left ⟨P.lt,le_rfl⟩,← he]
  exact tip_splice ..

theorem wait_more (hr : Record A B q ξ o) (hu : t < u)
    (hg : Gap (insert P.lo A ∪ insert P.hi B) t u)
    (ha : t ∉ insert P.lo A) (hb : t ∉ insert P.hi B) (w : Bool) :
    grow w P ξ t = grow w P ξ u := by
  simp only [Finset.mem_insert,not_or] at ha hb
  rw [grow,grow,gap_tip hg hu ha.1 hb.1,hr.wait t u hu (narrow hg) ha.2 hb.2]

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
