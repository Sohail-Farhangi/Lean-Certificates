module

public import PCoeff.AxisMixed

/-! # Splitting the signed difference into the two endpoint charges -/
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


variable {P Q : Span}

def fare (T : ℝ → ℝ) (P Q : Span) (m n h : ℕ) (y : ℝ) :=
  pay T Q.hi (Q.hi-Q.lo) y h - delta T n m P.lo P.hi y

theorem divided (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hu : follows p x U P.hi Q.hi) (hv : follows p x V P.lo Q.lo)
    (hm : 0 < U.length) (hn : 0 < V.length)
    (hi : Function.Injective (fun i : ℕ ↦ (p.iet x)^[i] P.hi))
    (hi' : Function.Injective (fun i : ℕ ↦ (p.iet x)^[i] P.lo))
    (hj : Suspend.height p (vector V - vector U) = 0)
    (hs : Foreign (p.iet x) U.length P.hi P.lo)
    (hs' : Foreign (p.iet x) V.length P.lo Q.hi) (hh : P.lo ≠ Q.hi) :
    skewSum p V - skewSum p U =
      fare (p.iet x) P Q U.length V.length U.length P.hi +
      fare (p.iet x) P Q U.length V.length V.length P.lo +
      ((V.length:ℝ) - U.length) := by
  simp only [fare,pay_weak,sub_sub_cancel,delta]
  linarith only [weak_total hp hx hi hu hm,weak_total hp hx hi' hv hn,
    mixed hp hx hu hv hj hs hs' hh]

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
