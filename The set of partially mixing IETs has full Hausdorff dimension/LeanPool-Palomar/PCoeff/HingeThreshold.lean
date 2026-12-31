module

public import PCoeff.HingeBlock
public import PCoeff.HingePaid

/-! # Lower bound for the loss at a fixed chart -/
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

variable (H : Detector r A J) {u ρ κ : ℝ}


include hc in
theorem fixed_loss (B : Boundary C M (window C hs H)) (hk : 4 ≤ k)
    (h : Enlarges H) (hκ : 0 < κ)
    (hl : ∀ᶠ u in 𝓝[>] (0:ℝ), κ ≤ bulk H u / scale k u) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, 0 < t → t < c → (sectionOf C M _ B).belowOne t := by
  obtain ⟨d,hd,h'⟩ := paid_of_lower C M hs hc H h hκ hl
  obtain ⟨V⟩ := volume_law C M hs hc H
  exact @Section.fixed k d (sectionOf C M _ B)
    (inferInstance : MeasurableSpace (Tape.Path (Gaps r A J))) (tapeLaw r A J)
    (tape_one C hs hc) hk V (universalAt H)
    (Eventually.of_forall fun u i ↦ meas_event i _) hd h'
    (Eventually.of_forall (keeps_universal C hs H))

end Return

end PMix.Fixed
