module

public import PCoeff.StrandEntry
public import PCoeff.StrandRear

/-! # The distinguished cut is strictly inside its return block -/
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

theorem internal (hx : x ∈ slice C.R) (hz : z ∈ source C.row C.L)
    (hu : Gently C u) (h : Walk C.row l q) (hw : Widths l (widthMap H x) y)
    (he : Ends q w i) (hv : Wins H u x z (pole l w)) :
    l ≠ [] ∧ l ≠ spell H := by
  constructor
  · rintro rfl
    cases h
    have ha := (width_apply C.cut H hx).1
    have hh := Return.drift C.cut C.standard C.bent C.swept hu.1 ha hz hv.2
    have ht (i) : 0 < height C.row z i :=
      (fee_pos C.cut).trans_le (source_floor C.cut C.standard hz i)
    rw [pole_jump (.nil _) C.standard.1 hw,← hw.2] at hh
    exact (entry_size C.standard.1 he (C.zone.1 _ ha).1 C.small ht).not_gt
      (hh.trans_lt hu.2.2.2.1)
  intro hh
  subst l
  have h₀ := hv.1 z hz w
  rw [vertical (C.cut.loop H) C.standard.1] at h₀
  exact lt_irrefl _ h₀

end Spot
end Peak.Channeled

end PMix.Fixed
