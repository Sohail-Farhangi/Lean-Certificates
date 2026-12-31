module

public import PCoeff.AxisBalance
public import PCoeff.AxisCenters

/-! # The reflected bound on the signed crossing count -/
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

theorem Woven.signed (hw : Woven p x hx L (insert P R) (insert Q R))
    (hp : p.Valid) (hr : p.bottom = p.top.reverse)
    (hl : L = ∑ i, x i) (h₀ : ¬ Ahead p x 0) (ha : P ∉ R) (hb : Q ∉ R)
    (hP : frame P L) (hQ : frame Q L)
    (hu : follows p x U P.hi Q.hi) (hv : follows p x V P.lo Q.lo)
    (hj : Suspend.height p (vector V - vector U) = 0)
    (hc : 2*c + ((V.length:ℝ)-U.length) = 1)
    (h : Ledger (p.iet x) L c P U.length V.length R)
    (ht : ∀ i, hub p x i ∈ Ioc 0 L) (hz : ∀ i, Avoid (insert P R) (hub p x i))
    (hd : Avoid R (L/2)) :
    (k:ℝ)-1 ≤ 2 * (skewSum p V - skewSum p U) := by
  have ht' : L/2 ∈ Ioc 0 L := by constructor <;> linarith only [hP.1,hP.2,P.lt]
  have he := hw.final hp hr hl h₀ ha hb
  rw [h.centers_eq (U:=U) (V:=V) ht hz ha,h.at_point ht' hd,h.balance hP hQ] at he
  linarith only [he,prefix_gap hp hr hj,skew_axis hp hx hr hl hu,skew_axis hp hx hr hl hv,
    congrArg (fun y ↦ ((k:ℝ)-1)*y) hc]

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
