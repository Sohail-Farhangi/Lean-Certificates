module

public import PCoeff.Detector

/-! # Reindexing an ambiguous window without a dependent cast -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open Tape
variable {ξ ζ : Tape.Path (Gaps r A J)} {s t : ℤ}

variable {u b D : ℝ}


open Pressure.Gauge
variable (H : Detector r A J)

def indecisive (W : Window (Gaps r A J) (Tape.Path (Gaps r A J))) (u : ℝ) (j : ℕ)
    (w : Block r A J n) :=
  (∃ ξ s, Reads W.letters ξ s w ∧ W.hit ξ (s+j)) ∧
   ¬ (guard u w ∧ ∀ ξ s, Reads W.letters ξ s w → W.hit ξ (s+j))

theorem recut_bad :
    recut ((window C hs H u).bad n) =
      {w : Block r A J (n+1+n) | indecisive (window C hs H u) u n w} := by
  have aux {l : ℕ} (he : 2*n+1 = l) :
      he ▸ (window C hs H u).bad n =
        {w : Block r A J l | indecisive (window C hs H u) u n w} := by
    subst l; rfl
  exact aux (by omega)

end Return

end PMix.Fixed
