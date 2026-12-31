module

public import PCoeff.ChartCase
public import PCoeff.ChartImage
public import PCoeff.BulkCompare

/-! # Measurability and an ordinary-volume formula for the stationary event -/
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

open PMix.Fixed.Clock
variable {d : ℝ}

open Edge PMix.Fixed.Clock.Score
variable {B u b : ℝ} {f : Space k} {w : Block r A J n}

open PMix.Fixed.Order
variable {g : Gaps r A J} {H : Block r A J 1} {i j : Fin k}


variable (hb : Bent r) (hw : Swept r A)
open Traverse
variable {x' y' : Space k} {ε ρ : ℝ} {o : Fin k}


open PMix.Fixed.Mosaic

open scoped Classical


include C hs
theorem observed_meas (hr : Rail r i) (hd : ∀ x ∈ slice J, Distinct r i x ε)
    (he : 0 < ε) (hu : u < 1) : MeasurableSet (observed (test r A J) u) := by
  let E := fun (w : Block r A J 1) ↦ ⋃ U : List (Fin k), accepted w i u (vector U)
  have hE (w : Block r A J 1) (x) (hx : x ∈ slice J) (y) (hy : y ∈ inlet r A) :
      (x,y) ∈ E w ↔ test r A J u (w 0) x y := by
    rw [word_test C hs hu hx (inlet_source hy)]
    exact mem_iUnion.trans (exists_congr (fun U ↦ accepted_iff C hs hr hx (hd _ hx) he))
  rw [observed_form (test r A J) hE]
  exact image_meas C hs fun w ↦ MeasurableSet.iUnion fun _ ↦ accepted_meas _ _ _ _

theorem shell_bulk (hr : Rail r i) (hd : ∀ x ∈ slice J, Distinct r i x ε)
    (he : 0 < ε) (hu : u < 1) :
    bulk (test r A J) u =
      volume.real (rawLift r A J (observed (test r A J) u)) / volume.real (rawLift r A J univ) :=
  raw_law C hs (observed_meas C hs hr hd he hu)

end Return
end PMix.Fixed
