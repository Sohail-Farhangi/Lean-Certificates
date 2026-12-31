module

public import PCoeff.ScoreFee

/-! # Exact identity for the coefficient pencil -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
variable {k n m : ℕ} {r p : Rows (Fin k)} {A J l b q : List (Arrow (Fin k))}
  {x y z v f τ : Space k} {s t u a c d D R M δ : ℝ} {i j w o : Fin k}
  {U V : List (Fin k)} {H : Block p A J 1}

variable (C : Return.Cut p A J) (hs : Standard p) (hb : Bent p) (hw : Swept p A)

namespace Bridge
variable {I : Marks p} (Z : Bridge p A J I)

open Incidence


theorem fee_apply (x y : Space k) :
    Z.fee x y = penalty p I.a I.b (Z.head x) (Z.suspended y) := rfl

theorem gain_apply (x y : Space k) :
    Z.gain x y = 2 * period p I.b (Z.head x) * height p (Z.suspended y) I.b := rfl

theorem base_apply (x y : Space k) :
    Z.baseForm x y = height p (Z.suspended y) ⬝ᵥ Z.head x := rfl

def score (s u : ℝ) := Incidence.pencil Z.fee Z.gain Z.baseForm s u

theorem score_apply (s u : ℝ) (x y : Space k) :
    Z.score s u x y = Z.fee x y - s * Z.gain x y - u * Z.baseForm x y := rfl

theorem area_eq (n : ℕ) (x y : Space k) :
    height p y ⬝ᵥ scene (Z.gap n) x = n * Z.gain x y + Z.baseForm x y := by
  rw [Z.actual,transport_area Z.pad.walk I.axis.1,Z.gain_apply,Z.base_apply,sized,
    stretch,dotProduct_add,dotProduct_smul,dot_atom,smul_eq_mul,suspended]
  push_cast
  ring

theorem tune (n : ℕ) (x y : Space k) (u : ℝ) :
    Z.score (n*u) u x y = 0 ↔ Z.target n x y u := by
  rw [Z.score_apply,target,Z.area_eq,show Z.toll x y = Z.fee x y from rfl]
  constructor <;> intro hh <;> linarith only [hh]

end Bridge

end Mosaic

end PMix.Fixed
