module

public import PCoeff.LawRear
public import PCoeff.SelectCell

/-! # Simultaneous decoding of a pair of endpoints -/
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


abbrev Endpoints (k : ℕ) := Space k × Space k

scoped instance : MeasurableSpace (Gaps r A J) := ⊤
scoped instance : MeasurableSingletonClass (Gaps r A J) where
  measurableSet_singleton _ := trivial

def decode (r : Rows (Fin k)) (A J : List (Arrow (Fin k)))
    (e : Endpoints k) : Tape.Path (Gaps r A J)
  | .ofNat i => Tape.select (fun w : Block r A J (i+1) ↦ tile w)
      (fun _ ↦ emptyGap r A J) e.1 (Fin.last i)
  | .negSucc i => Tape.select (fun w : Block r A J (i+1) ↦ rear w)
      (fun _ ↦ emptyGap r A J) e.2 0

include C hs in
theorem rear_forget (u : Block r A J n) (v : Block r A J m) :
    rear (Fin.append u v) ⊆ rear v := by
  rintro _ ⟨x,hx,rfl⟩
  rw [reverse_add C hs u v (inlet_source hx)]
  exact ⟨_,rear_sub C hs u ⟨_,hx,rfl⟩,rfl⟩

end Return

end PMix.Fixed
