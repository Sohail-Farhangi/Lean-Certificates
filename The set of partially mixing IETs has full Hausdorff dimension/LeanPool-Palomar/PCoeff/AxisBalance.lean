module

public import PCoeff.AxisFees
public import PCoeff.AxisCount

/-! # Charges of the two endpoint intervals -/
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


theorem Ledger.balance (h : Ledger T L c P m n R) (hp : frame P L) (hq : frame Q L) :
    fees L P Q R = 2*c + ends T L n P.lo Q.lo - ends T L m P.hi Q.hi := by
  rw [fees,pair_at,h.row (P.lt.trans_le hp.2) (hp.1.trans P.lt.le),
    h.row (Q.lt.trans_le hq.2) (hq.1.trans Q.lt.le),ends,ends]
  ring

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
