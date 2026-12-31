module

public import PCoeff.SeaWalk
public import PCoeff.FlowBarrier
public import PCoeff.TwinWidths
public import PCoeff.StrandInternal

/-! # All cut passages of a winning comparison -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed






variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Peak.Channeled
open PMix.Rauzy Return Defect Suspend Fabric
open scoped Matrix
variable {C : Channeled π} {x z : Fin k → ℝ} {s t : ℝ}

namespace Spot
variable {X Y : Spot C} {H : Block C.row C.L C.R 1}


open PMix.SectionMap

variable {f : Fin k → ℝ}

open PMix.Fixed.Clock Edge Traverse Traverse.Bank


open Prism.Hinge Prism.Hinge.Strand


variable {q : Rows (Fin k)} {w i : Fin k} {l : List (Arrow (Fin k))} {y : Fin k → ℝ}

open Traverse.Region
variable {M N : List (Arrow (Fin k))} {b : Fin k → ℝ} {a : ℝ} {j : Fin k}


theorem passages (X : Spot C) (hu : Gently C u) (h : Above C.row X.w X.z f (1-u))
    (hi : PMix.Window.Independent X.w) (h₀ : Walk C.row M q) (hw : Widths M X.w y)
    (hz : 0 ≤ ∑ i, undo M X.z i) :
    Riding.Sea.Uniform q y (undo M X.z) (C.row.jump X.w ⬝ᵥ f) u := by
  obtain ⟨_,hR,_⟩ := C.room X.front X.rear
  have hb := (C.bounds X.front X.rear).2.2
  have ht := C.small.trans_le hb.1
  have hs := Return.drift C.cut C.standard C.bent C.swept hu.1 X.front X.rear h
  have := X.sheet.std
  have he := Defect.realize hR X.sheet.calibrated ht X.sheet.unit
    (hs.trans hu.2.2.2.1.le) h.2
  refine Riding.Sea.walk X.sheet.floor X.sheet.calibrated C.small
    (t:=height C.row X.z ⬝ᵥ f) ?_ h₀ hw hz (Gate.widths_independent h₀ hw hi)
  exact (mul_le_of_le_one_left measureReal_nonneg hb.2).trans he

end Spot
end Peak.Channeled
end PMix.Fixed
