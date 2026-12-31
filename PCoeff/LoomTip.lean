module

public import PCoeff.LoomExtra
public import PCoeff.LoomOrigin

/-! # Putting one distinguished origin first or last -/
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


def tip (w : Bool) (t : ℝ) (X : List ℝ) := if w then t::X else X++[t]

def outside (w : Bool) (r : ℝ) := if w then (0:ℝ) else r

theorem tip_size (w : Bool) (t : ℝ) (X : List ℝ) :
    ((tip w t X).length:ℝ) = X.length + (1:ℝ) := by cases w <;> simp [tip]

theorem tip_splice (w : Bool) (t : ℝ) (X : List ℝ) :
    Splice (outside w X.length) t X (tip w t X) := by
  cases w
  · exact ⟨X,[],rfl,by simp,rfl⟩
  exact ⟨[],X,by simp [outside],rfl,rfl⟩

def addTip (w : Bool) (P : Span) (t : ℝ) (X : List ℝ) :=
  if P.lo < t ∧ t ≤ P.hi then tip w P.lo X else X

def drift (w : Bool) (P : Span) (t : ℝ) :=
  if w then band P.hi (P.hi-P.lo) t else 0

theorem drift_eq (P : Span) (t : ℝ) :
    band P.hi (P.hi-P.lo) t = if P.lo < t ∧ t ≤ P.hi then 1 else 0 := by
  rw [band,sub_sub_cancel,probe,probe]
  rcases lt_or_ge P.hi t with hh|hh
  · simp [P.lt.trans hh,hh,hh.not_ge]
  simp [hh,hh.not_gt]

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
