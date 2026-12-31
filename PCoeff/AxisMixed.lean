module

public import PCoeff.AxisSelf

/-! # A cross rank identity for disjoint orbit arcs -/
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

theorem mixed (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hu : follows p x U P.hi Q.hi) (hv : follows p x V P.lo Q.lo)
    (hj : Suspend.height p (vector V - vector U) = 0)
    (hs : Foreign (p.iet x) U.length P.hi P.lo)
    (hs' : Foreign (p.iet x) V.length P.lo Q.hi) (hh : P.lo ≠ Q.hi) :
    weak (p.iet x) U.length P.hi Q.lo - weak (p.iet x) V.length P.lo Q.hi =
      rank (p.iet x) U.length P.hi P.lo - rank (p.iet x) V.length P.lo P.hi := by
  have h : Run p x (vector V) V.length (P.lo-Q.lo) P.lo :=
    ⟨V,by rwa [sub_sub_cancel],rfl,rfl⟩
  have he := visits_eq hp hx h hu
  rw [pay_weak,sub_sub_cancel,same_jump hj,Arc.dual hp,Arc.perpendicular hp,
    weak_away (ending hu) hs,show probe P.lo P.hi = 0 from ite_eq_right P.lt.not_gt] at he
  rw [weak_away (ending hv) hs',show probe Q.hi Q.lo = 1 from ite_eq_left Q.lt]
  linarith only [he,probe_ne hh]

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
