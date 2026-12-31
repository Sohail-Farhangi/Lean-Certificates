module

public import PCoeff.OarThick

/-! # Arrival and departure multiplicities away from the outside endpoints -/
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


theorem Ledger.depart (h : Ledger T L c P m n R) (ht : t ∈ Ioc 0 L) (ha : P ∉ R) :
    thickness (insert P R) t = c + rank T n P.lo t - rank T m P.hi t := by
  have hh := h.thick ht
  unfold thickness at hh ⊢
  rw [Finset.sum_insert ha,hh,coreRank,coreRank]
  ring

theorem Ledger.arrive (h : Ledger T L c P m n R) (ht : t ∈ Ioc 0 L) (ha : Q ∉ R)
    (hu : T^[m] P.hi = Q.hi) (hv : T^[n] P.lo = Q.lo) :
    thickness (insert Q R) t = c + rank T n (T P.lo) t - rank T m (T P.hi) t := by
  have hh := h.thick ht
  unfold thickness at hh ⊢
  rw [Finset.sum_insert ha,hh,arrivals hu,arrivals hv]
  ring

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
