module

public import PCoeff.Alternative

/-! # Pressure upper bound for a detector with the stability alternative -/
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
variable (H : Detector r A J) {c : Block r A J 1} {w v : Block r A J n}


include M hc in
theorem detector_upper {R : Orders k} (hr : presents R r)
    (hf : Fades H) (h : Alternative H) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∃ L : Margin r A J (k-σ),
      ∃ B : Boundary C L (window C hs H), (sectionOf C L _ B).Cover R :=
  covered C M _ (thin_of_sample C M hs hc _ (friction C hs H h)
    (window_small C hs H hf)) hs hr (window_guard C hs H)

end Return

end PMix.Fixed
