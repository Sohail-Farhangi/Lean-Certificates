module

public import PCoeff.ScoreThree

/-! # Coordinate entries on the three-class subsystem -/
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


def colX (_Z : Bridge p A J I) (i : Fin k) := undo A (atom i)
def colY (i : Fin k) := product ℝ Z.front *ᵥ atom i

theorem gain_col (hj : j ≠ I.b) (x : Space k) :
    Z.gain x (Z.colY j) = 2 * period p I.b (Z.head x) := by
  rw [Z.gain_apply,suspended,colY,cancel' Z.pad.walk,top_probe I.axis hj,mul_one]

theorem spot (hi : i ≠ w) (hj : j ≠ w) :
    penalty p o w (atom i) (atom j) =
      if keyRow p o w i ≠ keyRow p o w j then 1 else 0 := by
  rw [penalty,Finset.sum_eq_single j]
  · rw [ite_eq_left hj,show atom j j = 1 by simp [atom],mul_one,mismatch,Finset.sum_eq_single i]
    · simp [hi,atom]
    · intro a _ ha
      simp [atom,ha]
    · simp
  · intro a _ ha
    simp [atom,ha]
  · simp

include C in
theorem score_col (hi : i ≠ I.b) (hj : j ≠ I.b) (t : ℝ) :
    Z.score t 0 (Z.colX i) (Z.colY j) =
      (if keyRow p I.a I.b i ≠ keyRow p I.a I.b j then 1 else 0) - 2*t := by
  rw [Z.score_apply,Z.gain_col hj,Z.fee_apply,head,colX,cancel C.left,period_probe I.axis hi,
    suspended,colY,cancel' Z.pad.walk,spot hi hj]
  ring

end Bridge

end Mosaic

end PMix.Fixed
