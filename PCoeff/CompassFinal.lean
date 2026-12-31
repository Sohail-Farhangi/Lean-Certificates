module

public import PCoeff.CompassTotal
public import PCoeff.CompassLow
public import PCoeff.CompassTwo
public import PCoeff.LoftUnit

/-! # The midpoint inequality for aligned partitions under reversal -/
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


variable {hx : ∀ i, 0 < x i}

theorem branch_sum (hp : p.Valid) (hr : p.bottom = p.top.reverse)
    (hx : ∀ i, 0 < x i) (hl : L = ∑ j, x j) (i : Fin k) :
    (branch p x hx i).lo + (branch p x hx i).hi = L - p.jump x i := by
  have ht := Reflected.flip hp.1 (hp.2.2 i).1 x
  rw [← hr,spanLen_full hp.1 (fun j ↦ (hp.2.2 j).1)] at ht
  simp only [branch,Rows.jump,hl]
  linarith only [ht]

theorem Woven.final (hw : Woven p x hx L (insert P R) (insert Q R))
    (hp : p.Valid) (hr : p.bottom = p.top.reverse)
    (hl : L = ∑ i, x i) (h₀ : ¬ Ahead p x 0) (ha : P ∉ R) (hb : Q ∉ R) :
    centers p x (insert P R) + layers R (L/2) ≤ fees L P Q R := by
  linarith only [hw.total hp hl (branch_sum hp hr hx hl), payout_low h₀ L R,
    insert_two ha hb p x L]

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
