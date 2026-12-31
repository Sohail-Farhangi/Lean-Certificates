module

public import PCoeff.OarFit

/-! # The signed count obstruction under a branchwise matching -/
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

theorem Fit.obstruction (h : Fit p x hx P Q U.length V.length L c R)
    (hk : 4 ≤ k) (hp : p.Valid) (hr : p.bottom = p.top.reverse)
    (hl : L = ∑ i, x i) (h₀ : ¬ Ahead p x 0)
    (hP : frame P L) (hQ : frame Q L)
    (hu : follows p x U P.hi Q.hi) (hv : follows p x V P.lo Q.lo)
    (hj : Suspend.height p (vector V - vector U) = 0)
    (hc : 2*c + ((V.length:ℝ)-U.length) = 1) :
    1 < skewSum p V - skewSum p U := by
  have he := (h.woven hp hr hl hu hv hc hP).signed hp hr hl h₀ h.left h.right
    hP hQ hu hv hj hc h.ledger (fun i ↦ ⟨(hub_inside hp hx hl i).1,(hub_inside hp hx hl i).2.le⟩)
    h.clean h.middle
  linarith only [he,show (4:ℝ) ≤ k by exact_mod_cast hk]

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
