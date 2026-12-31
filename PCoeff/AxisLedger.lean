module

public import PCoeff.AxisCore

/-! # A rank description of the two lists of interval endpoints -/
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


structure Ledger (T : ℝ → ℝ) (L c : ℝ) (P : Span) (m n : ℕ) (R : Finset Span) : Prop where
  low : ∀ t, 0 < t → ∑ r ∈ R, probe t r.lo = c + coreRank T n P.lo t
  high : ∀ t, t ≤ L → ∑ r ∈ R, probe t r.hi = coreRank T m P.hi t

def Avoid (R : Finset Span) (t : ℝ) := ∀ r ∈ R, t ≠ r.hi

theorem layer_term (ha : t ≠ P.hi) :
    (if P.live t then (1:ℝ) else 0) = probe t P.lo - probe t P.hi := by
  unfold Span.live probe
  rcases ha.lt_or_gt with hh|hh
  · simp [hh,hh.not_gt]
  simp [hh,hh.not_gt,P.lt.trans hh]

theorem Ledger.at_point (h : Ledger T L c P m n R) (ht : t ∈ Ioc 0 L)
    (ha : Avoid R t) :
    layers R t = c + coreRank T n P.lo t - coreRank T m P.hi t := by
  rw [layers,Finset.sum_congr rfl (fun r hr ↦ layer_term (ha r hr)),Finset.sum_sub_distrib,
    h.low _ ht.1,h.high _ ht.2]

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
