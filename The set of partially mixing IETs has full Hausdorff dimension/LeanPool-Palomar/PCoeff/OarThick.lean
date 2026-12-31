module

public import PCoeff.AxisSigned

/-! # A lower bound from a single open component -/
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


def thickness (D : Finset Span) (t : ℝ) := ∑ r ∈ D, (probe t r.lo - probe t r.hi)

theorem one_le (h : P ∈ D) (ht : P.live t) : 1 ≤ thickness D t := by
  have hs (r : Span) (_hr : r ∈ D) : 0 ≤ probe t r.lo - probe t r.hi := by
    unfold probe
    split_ifs <;> linarith [r.lt]
  refine le_trans ?_ (Finset.single_le_sum hs h)
  rw [probe,probe,ite_eq_left ht.1,ite_eq_right ht.2.not_gt,sub_zero]

theorem Ledger.thick (h : Ledger T L c P m n R) (ht : t ∈ Ioc 0 L) :
    thickness R t = c + coreRank T n P.lo t - coreRank T m P.hi t := by
  rw [thickness,Finset.sum_sub_distrib,h.low _ ht.1,h.high _ ht.2]

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
