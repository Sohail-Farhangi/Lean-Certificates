module

public import PCoeff.FrontPrefix
public import PCoeff.RectGap

/-! # Uniform control of a past cylinder conditional on future cylinders -/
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

open Sector
variable {U V : Set (Space k)}

open Rare
variable {b : ℝ} {w : Block r A J n}


include C M hs hc in
theorem across_gap (s : ℤ) (E : Set (Block r A J m)) {l : ℕ} (F : Set (Block r A J l))
    (hz : z ∈ tile w) (hl : n ≤ l) (h : event s F ⊆ letterAt s w) :
    let μ := tapeLaw r A J
    |μ.real (event (s-m) E ∩ event s F) -
      refValue r A z (rears E) * μ.real (event s F)| ≤
        2*blur C M n * μ.real (event s F) := by
  dsimp only
  rw [across C hs hc s E F,future_only C hs hc s F]
  exact rect_gap C M hs hz (fronts_prefix C F w hl h) (fronts_meas C F)
    (rears_sub C hs E) (rears_meas C hs E)

include C in
theorem center_mem (w : Block r A J n) : (tile w).Nonempty := by
  rw [← C.proj]
  exact C.br.nonempty.image _

end Return

end PMix.Fixed
