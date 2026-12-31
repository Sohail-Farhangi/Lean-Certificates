module

public import PCoeff.CompassCross

/-! # Clipping at endpoints outside an overlap keeps it whole or drops it -/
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


variable {O : Span}

theorem clip_earn (hl : ¬ CrossesAt P Q L O.lo) (hr : ¬ CrossesAt P Q L O.hi)
    (p : Rows (Fin k)) (x : Fin k → ℝ) :
    clipEarn p x L O P Q = if O.lo ≤ P.atLeft Q L ∧ P.atLeft Q L < O.hi
      then earn p x L P Q else 0 := by
  rw [crosses_at] at hl hr
  by_cases h : P.atLeft Q L < P.atRight Q L
  · have hm : P.meets Q L := meet_of (t:=(P.atLeft Q L + P.atRight Q L)/2)
      (by linarith) (by linarith)
    rw [clipEarn,earn,ite_eq_left hm,Span.mid]
    by_cases he : O.lo ≤ P.atLeft Q L ∧ P.atLeft Q L < O.hi
    · have ht : P.atRight Q L ≤ O.hi := not_lt.mp fun ht ↦ hr ⟨he.2,ht⟩
      rw [max_eq_right he.1,min_eq_right ht,ite_eq_left h,ite_eq_left he]
    rw [ite_eq_right he]
    refine ite_eq_right ?_
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    exact fun ht ↦ he ⟨not_lt.mp (fun hv ↦ hl ⟨hv,ht.1.2⟩),ht.2.1⟩
  have he : ¬ P.meets Q L := fun he ↦ h (Span.crosses he)
  rw [clipEarn,earn,ite_eq_right he,ite_self]
  exact ite_eq_right (not_lt.mpr ((min_le_right ..).trans ((not_lt.mp h).trans
    (le_max_right ..))))

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
