module

public import PCoeff.MosaicBalance
public import PCoeff.MosaicCloses

/-! # The exact lattice comparison in any standard order -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}

variable {o : Fin k}


theorem Buffer.loss (hl : Buffer p w L l) (h : Axis p o w A B)
    (ht : p.top = L++[w]) (hx : ∀ i, 0 < x i) (hm : 0 < m)
    (hd : d = m * period p w x) (hD : 2*d ≤ x w) (z : Fin k → ℝ) :
    height p z ⬝ᵥ x -
      value p (product ℝ l *ᵥ x) (product ℝ l *ᵥ z) (product ℝ l *ᵥ laps w m) (-d) =
        m * penalty p o w x z := by
  have hr := (rail_of h).initial_ready ht hx hm hd hD
  exact (hl.closes h.1 hr z).trans (balance h ht hx hm hd hr.short z)

end Mosaic

end PMix.Fixed
