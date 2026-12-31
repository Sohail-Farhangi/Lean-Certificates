module

public import PCoeff.GrowthOps
public import PCoeff.LinePhysical
public import PCoeff.SplitDepth

/-! # Polynomial bounds on the central word length and itinerary depth -/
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


open PMix.Fixed.Pencil

abbrev Moderate (F : Block r A J 1 → ℝ) := Grows (roof 1) F

include C

theorem grows_length :
    Moderate (fun H : Block r A J 1 ↦ Speed.length (spell H)) := by
  have : NeZero k := C.ne
  refine (Grows.base (roof (r:=r) (A:=A) (J:=J) 1)).mono fun H ↦ ?_
  rw [roof_poslen H (by decide),exp_log (Speed.length_pos _)]
  exact ⟨(Speed.length_pos _).le,le_rfl⟩

theorem grows_depth :
    Moderate (fun H : Block r A J 1 ↦ (depth A H : ℝ)) := by
  have : NeZero k := C.ne
  have hA := Speed.length_pos A
  refine (((Grows.const (roof (r:=r) (A:=A) (J:=J) 1) hA.le).mul (grows_length C)).add (Grows.const _ zero_le_one)).mono ?_
  intro H
  have hh := Speed.length_pos (spell H)
  exact ⟨Nat.cast_nonneg _,(Nat.ceil_lt_add_one (mul_pos hA hh).le).le⟩

end Return

end PMix.Fixed
